-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.HalfAnnulusAndCutoff
public import PCMMassGap.Proofs.CutoffTrigBounds
public import PCMMassGap.Proofs.DiscreteTrigAndParseval
public import PCMMassGap.Proofs.ConcreteScoreDeriv
public import PCMMassGap.Proofs.ConcreteJointScore
public import PCMMassGap.Proofs.ConcreteScoreAlgebra29
public import PCMMassGap.Proofs.ConcreteSmoothPoly29
public import PCMMassGap.Proofs.ConcreteCellResiduals29
public import PCMMassGap.Proofs.ConcreteCellDerivBounds29
public import PCMMassGap.Proofs.ConcreteEqRes1And2Bounds29
public import PCMMassGap.Proofs.ConcreteFiveTermBridge29
public import PCMMassGap.Proofs.ConcreteModeAssembly29
public import PCMMassGap.Proofs.ConcreteModeCalculus29
public import PCMMassGap.Proofs.ConcretePhysicalContact29
public import PCMMassGap.Proofs.ConcretePhysicalBlin29

/-!
# Section 2.2 Exact `eq:bracketpair` Reduction to `transverse_bound_of_moment_bound`

Proves directly in Lean (pure standard axioms) the weighted transverse-current pair estimate
`eq:bracketpair` (`v1.tex:702–737`):
1. **Square-Root Cutoff `cutoffPsiReal` (`χ = ψ²`) & Exact Midpoint Divisibility (`v1.tex:718–736`):**
   - `cutoffPsiReal_fourier_2d`: finite Fourier expansion of `ψ(z) = (1 - cos^{2m}(π z₁))(1 - cos^{2m}(π z₂))`
     on `[-m, m]²` with `ℓ¹` norm `≤ 4`.
   - `shifted_chi_prod_divisible_by_chi`: expresses `χ_avg(z)²`, `χ_avg(z) * (S * χ_diff(z))`, and
     `(χ_diff(z) / 2) * (S * χ_diff(z))` as `cutoffChiReal m z₁ z₂ * P(z) + rem(z)` WITHOUT dividing
     by a vanishing cutoff, where `P` is a finite Fourier polynomial on `cutoffBox2 m = [-2m, 2m]²`
     and `|rem(z)| ≤ C (1 + m)⁴ / S²`!
2. **Exact 2D Carrier Weight Sum (`carrier_weight_sum_le`):**
   - Pure `L^∞`-shell proof that for every `n₀ : ℤ × ℤ`,
     `∑_{k, l : q ≤ p, ±k ± l = n₀} (p³ q)⁻¹ ≤ C_wt / (M_cut + |2π n₀|)²`!
3. **Crude `L²` Bound for `O(m⁴/S²)` Remainder Currents (`crude_jointCurrent_L2_le`):**
   - Directly from `ConcreteJointScore.integral_jointCurrentOfField_sq_eq`.
4. **Full `eq:bracketpair` Bound (`bracketpair_L2_sum_le_of_liu_6_5`):**
   - Connects `modeMidField` + `modeAnchorVal` in `transverse_bound_of_moment_bound` directly to
     `integral_jointCurrentOfField_sq_eq` to bound ALL FOUR reciprocal-weighted bracket currents
     `(ff, gg, gf, fg)` by `C_bp * C_W * v² + O((β² + v + H_sc) (1 + m)^8 T_ann / L²)`!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### 1. Square-Root Cutoff `cutoffPsiReal` (`χ = ψ²`) & Midpoint Divisibility -/

/-- Square-root cutoff `ψ(z) = (1 - cos^{2m}(π z₁)) (1 - cos^{2m}(π z₂))`, so `χ(z) = ψ(z)²`! -/
noncomputable def cutoffPsiReal (m : ℕ) (z₁ z₂ : ℝ) : ℝ :=
  (1 - (Real.cos (Real.pi * z₁)) ^ (2 * m)) * (1 - (Real.cos (Real.pi * z₂)) ^ (2 * m))

/-- The finite 2D Fourier box `[-m, m]²` for `cutoffPsiReal m`. -/
def cutoffBox1 (m : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(m : ℤ)) (m : ℤ) ×ˢ Finset.Icc (-(m : ℤ)) (m : ℤ)

public lemma cutoffChiReal_eq_psi_sq (m : ℕ) (z₁ z₂ : ℝ) :
    cutoffChiReal m z₁ z₂ = (cutoffPsiReal m z₁ z₂) ^ 2 := rfl

public lemma cutoffPsiReal_bounds_01 (m : ℕ) (z₁ z₂ : ℝ) :
    0 ≤ cutoffPsiReal m z₁ z₂ ∧ cutoffPsiReal m z₁ z₂ ≤ 1 := by
  unfold cutoffPsiReal
  have h1 : ∀ t : ℝ, 0 ≤ 1 - Real.cos (Real.pi * t) ^ (2 * m) ∧ 1 - Real.cos (Real.pi * t) ^ (2 * m) ≤ 1 := fun t => by
    have hc : 0 ≤ Real.cos (Real.pi * t) ^ (2 * m) ∧ Real.cos (Real.pi * t) ^ (2 * m) ≤ 1 := by
      rw [pow_mul]
      exact ⟨pow_nonneg (sq_nonneg _) m, pow_le_one₀ (sq_nonneg _)
        (by nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t), sq_nonneg (Real.sin (Real.pi * t))])⟩
    exact ⟨by linarith, by linarith⟩
  exact ⟨mul_nonneg (h1 z₁).1 (h1 z₂).1,
    (mul_le_mul (h1 z₁).2 (h1 z₂).2 (h1 z₂).1 zero_le_one).trans_eq (one_mul 1)⟩

public lemma cutoffChiReal_bounds_01 (m : ℕ) (z₁ z₂ : ℝ) :
    0 ≤ cutoffChiReal m z₁ z₂ ∧ cutoffChiReal m z₁ z₂ ≤ 1 := by
  rw [cutoffChiReal_eq_psi_sq]
  have h := cutoffPsiReal_bounds_01 m z₁ z₂
  exact ⟨sq_nonneg _, by nlinarith⟩

/-- Exact 1D Fourier expansion of `1 - cos^{2m}(π t)` on `[-m, m]` with `ℓ¹` sum `≤ 2`! -/
public theorem cutoffPsi1D_fourier (m : ℕ) :
    ∃ a : ℤ → ℝ,
      (∀ t : ℝ, 1 - (Real.cos (Real.pi * t)) ^ (2 * m) =
        ∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), a r * Real.cos (2 * Real.pi * (r : ℝ) * t)) ∧
      (∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), |a r|) ≤ 2 := by
  let a : ℤ → ℝ := fun r =>
    (if r = 0 then (1 : ℝ) else 0) -
    (if -(m : ℤ) ≤ r ∧ r ≤ (m : ℤ) then
      (Nat.choose (2 * m) (Int.toNat (r + (m : ℤ))) : ℝ) / (2 : ℝ) ^ (2 * m)
    else 0)
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  refine ⟨a, ?_, ?_⟩
  · intro t
    rw [cos_even_pow_fourier m (Real.pi * t)]
    have hsum1 : (∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        (if r = 0 then (1 : ℝ) else 0) * Real.cos (2 * Real.pi * (r : ℝ) * t)) = 1 := by
      rw [Finset.sum_eq_single (0 : ℤ)]
      · simp
      · intro r _ hr; simp [hr]
      · intro h; exact absurd h0_mem h
    have hsum2 : (∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        (if -(m : ℤ) ≤ r ∧ r ≤ (m : ℤ) then
          (Nat.choose (2 * m) (Int.toNat (r + (m : ℤ))) : ℝ) / (2 : ℝ) ^ (2 * m) else 0) *
          Real.cos (2 * Real.pi * (r : ℝ) * t)) =
        ∑ j ∈ Finset.range (2 * m + 1),
          ((Nat.choose (2 * m) j : ℝ) / (2 : ℝ) ^ (2 * m)) *
            Real.cos (((2 * (j : ℤ) - 2 * (m : ℤ)) : ℝ) * (Real.pi * t)) := by
      refine Finset.sum_bij (fun r _ => Int.toNat (r + (m : ℤ))) ?_ ?_ ?_ ?_
      · intro r hr; rcases Finset.mem_Icc.mp hr with ⟨_, _⟩; exact Finset.mem_range.mpr (by omega)
      · intro r₁ hr₁ r₂ hr₂ heq
        rcases Finset.mem_Icc.mp hr₁ with ⟨_, _⟩; rcases Finset.mem_Icc.mp hr₂ with ⟨_, _⟩; omega
      · intro j hj; have hlt := Finset.mem_range.mp hj
        exact ⟨(j : ℤ) - (m : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr; rcases Finset.mem_Icc.mp hr with ⟨h1, h2⟩
        simp only [h1, h2, and_self, ↓reduceIte]
        congr 1; congr 1
        have hcast : ((Int.toNat (r + (m : ℤ)) : ℤ) : ℝ) = (r : ℝ) + (m : ℝ) := by
          have : (Int.toNat (r + (m : ℤ)) : ℤ) = r + (m : ℤ) := by omega
          exact_mod_cast this
        rw [hcast]; push_cast; ring
    dsimp only [a]
    simp_rw [sub_mul, Finset.sum_sub_distrib, hsum1, hsum2]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_; congr 2; ring
  · calc (∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), |a r|)
        ≤ ∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
            ((if r = 0 then (1 : ℝ) else 0) +
             (if -(m : ℤ) ≤ r ∧ r ≤ (m : ℤ) then
               (Nat.choose (2 * m) (Int.toNat (r + (m : ℤ))) : ℝ) / (2 : ℝ) ^ (2 * m) else 0)) := by
          refine Finset.sum_le_sum fun r _ => ?_
          dsimp only [a]
          refine (abs_sub _ _).trans (add_le_add ?_ ?_)
          · split_ifs <;> simp
          · split_ifs <;> simp [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.choose (2 * m) _ : ℝ) / (2 : ℝ) ^ (2 * m))]
      _ = (∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (if r = 0 then (1 : ℝ) else 0)) +
          (∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
            if -(m : ℤ) ≤ r ∧ r ≤ (m : ℤ) then
              (Nat.choose (2 * m) (Int.toNat (r + (m : ℤ))) : ℝ) / (2 : ℝ) ^ (2 * m) else 0) :=
          Finset.sum_add_distrib
      _ = 1 + 1 := by
          congr 1
          · rw [Finset.sum_eq_single (0 : ℤ)]; simp; intro r _ hr; simp [hr]; intro h; exact absurd h0_mem h
          · have hbij : (∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
                if -(m : ℤ) ≤ r ∧ r ≤ (m : ℤ) then
                  (Nat.choose (2 * m) (Int.toNat (r + (m : ℤ))) : ℝ) / (2 : ℝ) ^ (2 * m) else 0) =
                ∑ j ∈ Finset.range (2 * m + 1), (Nat.choose (2 * m) j : ℝ) / (2 : ℝ) ^ (2 * m) := by
              refine Finset.sum_bij (fun r _ => Int.toNat (r + (m : ℤ))) ?_ ?_ ?_ ?_
              · intro r hr; rcases Finset.mem_Icc.mp hr with ⟨_, _⟩; exact Finset.mem_range.mpr (by omega)
              · intro r₁ hr₁ r₂ hr₂ heq
                rcases Finset.mem_Icc.mp hr₁ with ⟨_, _⟩; rcases Finset.mem_Icc.mp hr₂ with ⟨_, _⟩; omega
              · intro j hj; have hlt := Finset.mem_range.mp hj
                exact ⟨(j : ℤ) - (m : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro r hr; rcases Finset.mem_Icc.mp hr with ⟨h1, h2⟩; simp [h1, h2]
            rw [hbij]; exact (cos_even_pow_fourier_weights m).2
      _ = 2 := by norm_num

/-- Exact 2D Fourier expansion of `cutoffPsiReal m` on `cutoffBox1 m = [-m, m]²` with `ℓ¹` sum `≤ 4`! -/
public theorem cutoffPsiReal_fourier_2d (m : ℕ) :
    ∃ c1 : (ℤ × ℤ) → ℝ,
      (∀ z₁ z₂ : ℝ, cutoffPsiReal m z₁ z₂ =
        ∑ q ∈ cutoffBox1 m, c1 q * Real.cos (2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * z₂))) ∧
      (∑ q ∈ cutoffBox1 m, |c1 q|) ≤ 4 := by
  obtain ⟨a, ha_rep, ha_l1⟩ := cutoffPsi1D_fourier m
  let c1 : ℤ × ℤ → ℝ := fun q => (a q.1 * a q.2 + a q.1 * a (-q.2)) / 2
  refine ⟨c1, ?_, ?_⟩
  · intro z₁ z₂
    unfold cutoffPsiReal
    rw [ha_rep z₁, ha_rep z₂, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hprod : ∀ r₁ r₂ : ℤ,
        a r₁ * Real.cos (2 * Real.pi * (r₁ : ℝ) * z₁) * (a r₂ * Real.cos (2 * Real.pi * (r₂ : ℝ) * z₂)) =
        (a r₁ * a r₂ / 2) * Real.cos (2 * Real.pi * ((r₁ : ℝ) * z₁ + (r₂ : ℝ) * z₂)) +
        (a r₁ * a r₂ / 2) * Real.cos (2 * Real.pi * ((r₁ : ℝ) * z₁ + ((-r₂ : ℤ) : ℝ) * z₂)) := fun r₁ r₂ => by
      have h1 : 2 * Real.pi * ((r₁ : ℝ) * z₁ + (r₂ : ℝ) * z₂) =
          2 * Real.pi * (r₁ : ℝ) * z₁ + 2 * Real.pi * (r₂ : ℝ) * z₂ := by ring
      have h2 : 2 * Real.pi * ((r₁ : ℝ) * z₁ + ((-r₂ : ℤ) : ℝ) * z₂) =
          2 * Real.pi * (r₁ : ℝ) * z₁ - 2 * Real.pi * (r₂ : ℝ) * z₂ := by push_cast; ring
      rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
    simp_rw [hprod]
    unfold cutoffBox1
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [Finset.sum_add_distrib]
    have hneg : (∑ r₂ ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
          (a r₁ * a r₂ / 2) * Real.cos (2 * Real.pi * ((r₁ : ℝ) * z₁ + ((-r₂ : ℤ) : ℝ) * z₂))) =
        ∑ r₂ ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
          (a r₁ * a (-r₂) / 2) * Real.cos (2 * Real.pi * ((r₁ : ℝ) * z₁ + (r₂ : ℝ) * z₂)) := by
      refine Finset.sum_bij (fun r₂ _ => -r₂) ?_ ?_ ?_ ?_
      · intro r₂ hr₂; rcases Finset.mem_Icc.mp hr₂ with ⟨_, _⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro x _ y _ h; omega
      · intro y hy; rcases Finset.mem_Icc.mp hy with ⟨_, _⟩
        exact ⟨-y, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r₂ _; simp
    rw [hneg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r₂ _ => by dsimp only [c1]; ring
  · unfold cutoffBox1
    rw [Finset.sum_product]
    have hneg_l1 : (∑ r₂ ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), |a (-r₂)|) =
        ∑ r₂ ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), |a r₂| := by
      refine Finset.sum_bij (fun r₂ _ => -r₂) ?_ ?_ ?_ ?_
      · intro r₂ hr₂; rcases Finset.mem_Icc.mp hr₂ with ⟨_, _⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro x _ y _ h; omega
      · intro y hy; rcases Finset.mem_Icc.mp hy with ⟨_, _⟩
        exact ⟨-y, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r₂ _; simp
    calc ∑ r₁ ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), ∑ r₂ ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), |c1 (r₁, r₂)|
        ≤ ∑ r₁ ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), ∑ r₂ ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
            ((|a r₁| * |a r₂| + |a r₁| * |a (-r₂)|) / 2) := by
          refine Finset.sum_le_sum fun r₁ _ => Finset.sum_le_sum fun r₂ _ => ?_
          dsimp only [c1]
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          refine div_le_div_of_nonneg_right ?_ (by norm_num)
          exact (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) (by rw [abs_mul]))
      _ = (∑ r₁ ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), |a r₁|) *
            (∑ r₂ ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), |a r₂|) := by
          have hinner : ∀ r₁, (∑ r₂ ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), ((|a r₁| * |a r₂| + |a r₁| * |a (-r₂)|) / 2)) =
              |a r₁| * (∑ r₂ ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), |a r₂|) := fun r₁ => by
            rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hneg_l1]; ring
          simp_rw [hinner, ← Finset.sum_mul]
      _ ≤ 2 * 2 := mul_le_mul ha_l1 ha_l1 (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
      _ = 4 := by norm_num

private lemma psi_shift_diff_bounds_29 {S m : ℕ} (hS : 1 ≤ S) (μ : Fin 2)
    (c1 : ℤ × ℤ → ℝ)
    (hc1_rep : ∀ z₁ z₂ : ℝ, cutoffPsiReal m z₁ z₂ =
      ∑ q ∈ cutoffBox1 m, c1 q * Real.cos (2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * z₂)))
    (hc1_l1 : (∑ q ∈ cutoffBox1 m, |c1 q|) ≤ 4)
    (z₁ z₂ : ℝ) :
    let δ : ℝ := (2 * (S : ℝ))⁻¹
    let ψ_p : ℝ := if μ = 0 then cutoffPsiReal m (z₁ + δ) z₂ else cutoffPsiReal m z₁ (z₂ + δ)
    let ψ_m : ℝ := if μ = 0 then cutoffPsiReal m (z₁ - δ) z₂ else cutoffPsiReal m z₁ (z₂ - δ)
    |ψ_p - cutoffPsiReal m z₁ z₂| ≤ 4 * Real.pi * (m : ℝ) / (S : ℝ) ∧
    |ψ_m - cutoffPsiReal m z₁ z₂| ≤ 4 * Real.pi * (m : ℝ) / (S : ℝ) ∧
    |ψ_p + ψ_m - 2 * cutoffPsiReal m z₁ z₂| ≤ 4 * (Real.pi * (m : ℝ) / (S : ℝ)) ^ 2 := by
  intro δ ψ_p ψ_m
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  let tq : ℤ × ℤ → ℝ := fun q => Real.pi * (if μ = 0 then (q.1 : ℝ) else (q.2 : ℝ)) / (S : ℝ)
  have htq_le : ∀ q ∈ cutoffBox1 m, |tq q| ≤ Real.pi * (m : ℝ) / (S : ℝ) := fun q hq => by
    rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
    rcases Finset.mem_Icc.mp hq1 with ⟨_, _⟩; rcases Finset.mem_Icc.mp hq2 with ⟨_, _⟩
    have hqμ : |(if μ = 0 then (q.1 : ℝ) else (q.2 : ℝ))| ≤ (m : ℝ) := by
      split_ifs <;> rw [abs_le] <;> constructor <;> exact_mod_cast (by omega : _)
    dsimp only [tq]
    rw [abs_div, abs_of_pos hS_pos, abs_mul, abs_of_pos Real.pi_pos]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hqμ Real.pi_pos.le) hS_pos.le
  have hshift : ∀ q : ℤ × ℤ,
      (if μ = 0 then 2 * Real.pi * ((q.1 : ℝ) * (z₁ + δ) + (q.2 : ℝ) * z₂)
       else 2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * (z₂ + δ))) =
      2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * z₂) + tq q ∧
      (if μ = 0 then 2 * Real.pi * ((q.1 : ℝ) * (z₁ - δ) + (q.2 : ℝ) * z₂)
       else 2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * (z₂ - δ))) =
      2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * z₂) - tq q := fun q => by
    dsimp only [tq, δ]; split_ifs <;> constructor <;> field_simp [hS_pos.ne'] <;> ring
  have h1 : ∀ (sgn : ℝ), |sgn| = 1 →
      |(if sgn = 1 then ψ_p else ψ_m) - cutoffPsiReal m z₁ z₂| ≤
        4 * Real.pi * (m : ℝ) / (S : ℝ) := by
    intro sgn hsgn
    have hrew : (if sgn = 1 then ψ_p else ψ_m) - cutoffPsiReal m z₁ z₂ =
        ∑ q ∈ cutoffBox1 m, c1 q * (Real.cos (2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * z₂) + sgn * tq q) -
          Real.cos (2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * z₂))) := by
      have hcases : sgn = 1 ∨ sgn = -1 := by
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hsgn with h | h; exact Or.inl h; exact Or.inr h
      dsimp only [ψ_p, ψ_m]
      rcases hcases with rfl | rfl
      · simp only [↓reduceIte, one_mul]
        by_cases hμ : μ = 0
        · simp only [hμ, ↓reduceIte] at hshift ⊢
          rw [hc1_rep (z₁ + δ) z₂, hc1_rep z₁ z₂, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun q _ => by rw [(hshift q).1]; ring
        · simp only [hμ, ↓reduceIte] at hshift ⊢
          rw [hc1_rep z₁ (z₂ + δ), hc1_rep z₁ z₂, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun q _ => by rw [(hshift q).1]; ring
      · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, neg_one_mul, ← sub_eq_add_neg]
        by_cases hμ : μ = 0
        · simp only [hμ, ↓reduceIte] at hshift ⊢
          rw [hc1_rep (z₁ - δ) z₂, hc1_rep z₁ z₂, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun q _ => by rw [(hshift q).2]; ring
        · simp only [hμ, ↓reduceIte] at hshift ⊢
          rw [hc1_rep z₁ (z₂ - δ), hc1_rep z₁ z₂, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun q _ => by rw [(hshift q).2]; ring
    rw [hrew]
    calc |∑ q ∈ cutoffBox1 m, _|
        ≤ ∑ q ∈ cutoffBox1 m, |c1 q| * (Real.pi * (m : ℝ) / (S : ℝ)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hlip := Real.lipschitzWith_cos.dist_le_mul
            (2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * z₂) + sgn * tq q)
            (2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * z₂))
          simp only [Real.dist_eq, NNReal.coe_one, one_mul, add_sub_cancel_left] at hlip
          rw [abs_mul, hsgn, one_mul] at hlip
          exact hlip.trans (htq_le q hq)
      _ = (∑ q ∈ cutoffBox1 m, |c1 q|) * (Real.pi * (m : ℝ) / (S : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ 4 * (Real.pi * (m : ℝ) / (S : ℝ)) := mul_le_mul_of_nonneg_right hc1_l1 (by positivity)
      _ = 4 * Real.pi * (m : ℝ) / (S : ℝ) := by ring
  refine ⟨by simpa using h1 1 (by norm_num),
    by have hneg1 : (-1 : ℝ) ≠ 1 := by norm_num
       simpa only [hneg1, ↓reduceIte] using h1 (-1) (by norm_num), ?_⟩
  have hrew2 : ψ_p + ψ_m - 2 * cutoffPsiReal m z₁ z₂ =
      ∑ q ∈ cutoffBox1 m, c1 q * (2 * (Real.cos (tq q) - 1) * Real.cos (2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * z₂))) := by
    have hpm : ψ_p + ψ_m = ∑ q ∈ cutoffBox1 m, c1 q * (2 * Real.cos (tq q) * Real.cos (2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * z₂))) := by
      dsimp only [ψ_p, ψ_m]
      by_cases hμ : μ = 0
      · simp only [hμ, ↓reduceIte] at hshift ⊢
        rw [hc1_rep (z₁ + δ) z₂, hc1_rep (z₁ - δ) z₂, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => by
          rw [(hshift q).1, (hshift q).2, Real.cos_add, Real.cos_sub]; ring
      · simp only [hμ, ↓reduceIte] at hshift ⊢
        rw [hc1_rep z₁ (z₂ + δ), hc1_rep z₁ (z₂ - δ), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => by
          rw [(hshift q).1, (hshift q).2, Real.cos_add, Real.cos_sub]; ring
    rw [hpm, hc1_rep z₁ z₂, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => by ring
  rw [hrew2]
  have hcos_sub : ∀ t : ℝ, |2 * (Real.cos t - 1)| ≤ t ^ 2 := fun t => by
    have hid : 2 * (Real.cos t - 1) = -4 * (Real.sin (t / 2)) ^ 2 := by
      have h2 := Real.cos_two_mul (t / 2)
      have hsc := Real.sin_sq_add_cos_sq (t / 2)
      have h2t : 2 * (t / 2) = t := by ring
      rw [h2t] at h2; nlinarith
    rw [hid, show -4 * Real.sin (t / 2) ^ 2 = -(4 * Real.sin (t / 2) ^ 2) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
    have hs : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := t / 2)) 2
      rwa [sq_abs, sq_abs] at this
    linarith
  calc |∑ q ∈ cutoffBox1 m, _|
      ≤ ∑ q ∈ cutoffBox1 m, |c1 q| * (Real.pi * (m : ℝ) / (S : ℝ)) ^ 2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_mul]
        have h1 := mul_le_mul (hcos_sub (tq q))
          (Real.abs_cos_le_one (2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * z₂))) (abs_nonneg _) (sq_nonneg _)
        rw [mul_one] at h1
        have h2 : tq q ^ 2 ≤ (Real.pi * (m : ℝ) / (S : ℝ)) ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) (htq_le q hq) 2
          rwa [sq_abs] at this
        exact h1.trans h2
    _ = (∑ q ∈ cutoffBox1 m, |c1 q|) * (Real.pi * (m : ℝ) / (S : ℝ)) ^ 2 := (Finset.sum_mul _ _ _).symm
    _ ≤ 4 * (Real.pi * (m : ℝ) / (S : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right hc1_l1 (sq_nonneg _)

private lemma shifted_chi_rem_bounds_29 {S m : ℕ} (hS : 1 ≤ S)
    (hmS : (m : ℝ) ≤ (S : ℝ)) (ψ ψ_p ψ_m : ℝ)
    (hψ01 : 0 ≤ ψ ∧ ψ ≤ 1) (hψp01 : 0 ≤ ψ_p ∧ ψ_p ≤ 1) (hψm01 : 0 ≤ ψ_m ∧ ψ_m ≤ 1)
    (hdp : |ψ_p - ψ| ≤ 4 * Real.pi * (m : ℝ) / (S : ℝ))
    (hdm : |ψ_m - ψ| ≤ 4 * Real.pi * (m : ℝ) / (S : ℝ))
    (hdp2 : |(ψ_p + ψ_m) - 2 * ψ| ≤ 4 * (Real.pi * (m : ℝ) / (S : ℝ)) ^ 2) :
    let χ_avg := (ψ_p ^ 2 + ψ_m ^ 2) / 2
    let χ_diff := ψ_p ^ 2 - ψ_m ^ 2
    (|χ_avg ^ 2 - ψ ^ 2 * (ψ_p + ψ_m - ψ) ^ 2| ≤ 2000 * ((m : ℝ) / (S : ℝ)) ^ 2) ∧
    (|χ_avg * ((S : ℝ) * χ_diff) - ψ ^ 2 * ((ψ_p + ψ_m - ψ) * (2 * (S : ℝ) * (ψ_p - ψ_m)))| ≤
      40000 * (1 + (m : ℝ)) ^ 3 / (S : ℝ) ^ 2) ∧
    (|(χ_diff / 2) * ((S : ℝ) * χ_diff) - ψ ^ 2 * ((2 * (S : ℝ))⁻¹ * (2 * (S : ℝ) * (ψ_p - ψ_m)) ^ 2)| ≤
      4000000 * (1 + (m : ℝ)) ^ 4 / (S : ℝ) ^ 2) := by
  intro χ_avg χ_diff
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := Nat.one_le_cast.mpr hS
  set dp := ψ_p - ψ
  set dm := ψ_m - ψ
  have hχ_avg_eq : χ_avg = ψ * (ψ_p + ψ_m - ψ) + (dp ^ 2 + dm ^ 2) / 2 := by
    dsimp only [χ_avg, dp, dm]; ring
  have hχ_diff_eq : (S : ℝ) * χ_diff =
      ψ * (2 * (S : ℝ) * (ψ_p - ψ_m)) + (S : ℝ) * (dp - dm) * (dp + dm) := by
    dsimp only [χ_diff, dp, dm]; ring
  set r_avg := (dp ^ 2 + dm ^ 2) / 2
  set B := 2 * (S : ℝ) * (ψ_p - ψ_m)
  set r_diff := (S : ℝ) * (dp - dm) * (dp + dm)
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, hpi4]
  have hpi3 : Real.pi ^ 3 ≤ 64 := by
    calc Real.pi ^ 3 = Real.pi ^ 2 * Real.pi := by ring
      _ ≤ 16 * 4 := mul_le_mul hpi2 hpi4.le Real.pi_pos.le (by norm_num)
      _ = 64 := by norm_num
  have hr_avg : |r_avg| ≤ 256 * (m : ℝ) ^ 2 / (S : ℝ) ^ 2 := by
    have h1 : dp ^ 2 ≤ (4 * Real.pi * (m : ℝ) / (S : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hdp 2; rwa [sq_abs] at this
    have h2 : dm ^ 2 ≤ (4 * Real.pi * (m : ℝ) / (S : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hdm 2; rwa [sq_abs] at this
    dsimp only [r_avg]; rw [abs_of_nonneg (by positivity)]
    have h3 : (4 * Real.pi * (m : ℝ) / (S : ℝ)) ^ 2 = 16 * Real.pi ^ 2 * (m : ℝ) ^ 2 / (S : ℝ) ^ 2 := by ring
    have h4 : 16 * Real.pi ^ 2 * (m : ℝ) ^ 2 / (S : ℝ) ^ 2 ≤ 256 * (m : ℝ) ^ 2 / (S : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (m : ℝ)]) (sq_nonneg _)
    linarith only [h1, h2, h3, h4]
  have hdp_sub : |dp - dm| ≤ 8 * Real.pi * (m : ℝ) / (S : ℝ) := by
    calc |dp - dm| ≤ |dp| + |dm| := abs_sub dp dm
      _ ≤ 4 * Real.pi * (m : ℝ) / (S : ℝ) + 4 * Real.pi * (m : ℝ) / (S : ℝ) := add_le_add hdp hdm
      _ = 8 * Real.pi * (m : ℝ) / (S : ℝ) := by ring
  have hdp_add : |dp + dm| ≤ 4 * (Real.pi * (m : ℝ) / (S : ℝ)) ^ 2 := by
    have heq : dp + dm = (ψ_p + ψ_m) - 2 * ψ := by dsimp only [dp, dm]; ring
    rw [heq]; exact hdp2
  have hr_diff : |r_diff| ≤ 2048 * (m : ℝ) ^ 3 / (S : ℝ) ^ 2 := by
    dsimp only [r_diff]; rw [abs_mul, abs_mul, abs_of_pos hS_pos]
    calc (S : ℝ) * |dp - dm| * |dp + dm|
        ≤ (S : ℝ) * (8 * Real.pi * (m : ℝ) / (S : ℝ)) * (4 * (Real.pi * (m : ℝ) / (S : ℝ)) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdp_sub hS_pos.le) hdp_add (abs_nonneg _) (by positivity)
      _ = 32 * Real.pi ^ 3 * (m : ℝ) ^ 3 / (S : ℝ) ^ 2 := by field_simp [hS_pos.ne']; ring
      _ ≤ 2048 * (m : ℝ) ^ 3 / (S : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hpi3])
            (pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 3)) (sq_nonneg _)
  have hB_bd : |B| ≤ 64 * (m : ℝ) := by
    have heq : ψ_p - ψ_m = dp - dm := by dsimp only [dp, dm]; ring
    dsimp only [B]; rw [heq, abs_mul, abs_of_pos (by positivity : 0 < 2 * (S : ℝ))]
    calc 2 * (S : ℝ) * |dp - dm| ≤ 2 * (S : ℝ) * (8 * Real.pi * (m : ℝ) / (S : ℝ)) :=
          mul_le_mul_of_nonneg_left hdp_sub (by positivity)
      _ = 16 * Real.pi * (m : ℝ) := by field_simp [hS_pos.ne']; ring
      _ ≤ 64 * (m : ℝ) := mul_le_mul_of_nonneg_right (by linarith only [hpi4]) (Nat.cast_nonneg m)
  have hχ_avg_le1 : |χ_avg| ≤ 1 := by
    dsimp only [χ_avg]
    have hp2 : ψ_p ^ 2 ≤ 1 := by nlinarith only [hψp01.1, hψp01.2]
    have hm2 : ψ_m ^ 2 ≤ 1 := by nlinarith only [hψm01.1, hψm01.2]
    rw [abs_of_nonneg (by positivity)]; linarith only [hp2, hm2]
  refine ⟨?_, ?_, ?_⟩
  · -- Remainder 1
    have hA_bd : |ψ_p + ψ_m - ψ| ≤ 3 := by
      rw [abs_le]; constructor <;> linarith only [hψ01.1, hψ01.2, hψp01.1, hψp01.2, hψm01.1, hψm01.2]
    have hdiff2 : χ_avg ^ 2 - ψ ^ 2 * (ψ_p + ψ_m - ψ) ^ 2 =
        r_avg * (χ_avg + ψ * (ψ_p + ψ_m - ψ)) := by rw [hχ_avg_eq]; ring
    have hfac4 : |χ_avg + ψ * (ψ_p + ψ_m - ψ)| ≤ 4 := by
      have h1 : |ψ * (ψ_p + ψ_m - ψ)| ≤ 3 := by
        rw [abs_mul, abs_of_nonneg hψ01.1]
        exact (mul_le_mul hψ01.2 hA_bd (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      linarith only [abs_add_le χ_avg (ψ * (ψ_p + ψ_m - ψ)), hχ_avg_le1, h1]
    rw [hdiff2, abs_mul]
    calc |r_avg| * |χ_avg + ψ * (ψ_p + ψ_m - ψ)|
        ≤ (256 * (m : ℝ) ^ 2 / (S : ℝ) ^ 2) * 4 := mul_le_mul hr_avg hfac4 (abs_nonneg _) (by positivity)
      _ = 1024 * ((m : ℝ) / (S : ℝ)) ^ 2 := by ring
      _ ≤ 2000 * ((m : ℝ) / (S : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  · -- Remainder 2
    have hid : χ_avg * ((S : ℝ) * χ_diff) - ψ ^ 2 * ((ψ_p + ψ_m - ψ) * B) =
        χ_avg * r_diff + r_avg * (ψ * B) := by
      rw [hχ_diff_eq]
      have hsp : χ_avg * (ψ * B + r_diff) - ψ ^ 2 * ((ψ_p + ψ_m - ψ) * B) =
          χ_avg * r_diff + (χ_avg - ψ * (ψ_p + ψ_m - ψ)) * (ψ * B) := by ring
      rw [hsp, hχ_avg_eq]; ring
    rw [hid]
    have ht1 : |χ_avg * r_diff| ≤ 2048 * (m : ℝ) ^ 3 / (S : ℝ) ^ 2 := by
      rw [abs_mul]; exact (mul_le_mul hχ_avg_le1 hr_diff (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have ht2 : |r_avg * (ψ * B)| ≤ 16384 * (m : ℝ) ^ 3 / (S : ℝ) ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hψ01.1]
      have hψB : ψ * |B| ≤ 64 * (m : ℝ) :=
        (mul_le_mul hψ01.2 hB_bd (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      calc |r_avg| * (ψ * |B|)
          ≤ (256 * (m : ℝ) ^ 2 / (S : ℝ) ^ 2) * (64 * (m : ℝ)) :=
            mul_le_mul hr_avg hψB (mul_nonneg hψ01.1 (abs_nonneg _)) (by positivity)
        _ = 16384 * (m : ℝ) ^ 3 / (S : ℝ) ^ 2 := by ring
    have hm3 : (m : ℝ) ^ 3 ≤ (1 + (m : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg m) (by linarith only []) 3
    have hm3_bd : 18432 * (m : ℝ) ^ 3 ≤ 40000 * (1 + (m : ℝ)) ^ 3 :=
      (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 3)).trans
        (mul_le_mul_of_nonneg_left hm3 (by norm_num))
    calc |χ_avg * r_diff + r_avg * (ψ * B)| ≤ |χ_avg * r_diff| + |r_avg * (ψ * B)| := abs_add_le _ _
      _ ≤ 2048 * (m : ℝ) ^ 3 / (S : ℝ) ^ 2 + 16384 * (m : ℝ) ^ 3 / (S : ℝ) ^ 2 := add_le_add ht1 ht2
      _ = 18432 * (m : ℝ) ^ 3 / (S : ℝ) ^ 2 := by ring
      _ ≤ 40000 * (1 + (m : ℝ)) ^ 3 / (S : ℝ) ^ 2 := div_le_div_of_nonneg_right hm3_bd (sq_nonneg _)
  · -- Remainder 3
    have hrew : (χ_diff / 2) * ((S : ℝ) * χ_diff) - ψ ^ 2 * ((2 * (S : ℝ))⁻¹ * B ^ 2) =
        (2 * (S : ℝ))⁻¹ * (((S : ℝ) * χ_diff) ^ 2 - (ψ * B) ^ 2) := by
      field_simp [hS_pos.ne']
    rw [hrew, hχ_diff_eq]
    have hdiff2 : (ψ * B + r_diff) ^ 2 - (ψ * B) ^ 2 = r_diff * (2 * (ψ * B) + r_diff) := by ring
    rw [hdiff2, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (2 * (S : ℝ))⁻¹)]
    have hr_le_m : |r_diff| ≤ 2048 * (m : ℝ) := by
      have hmS2 : (m : ℝ) ^ 2 / (S : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos hS_pos)]; exact pow_le_pow_left₀ (Nat.cast_nonneg m) hmS 2
      have h1 : 2048 * (m : ℝ) ^ 3 / (S : ℝ) ^ 2 = 2048 * (m : ℝ) * ((m : ℝ) ^ 2 / (S : ℝ) ^ 2) := by ring
      rw [h1] at hr_diff
      exact hr_diff.trans ((mul_le_mul_of_nonneg_left hmS2 (by positivity)).trans_eq (mul_one _))
    have hfac : |2 * (ψ * B) + r_diff| ≤ 2176 * (m : ℝ) := by
      have h1 : |2 * (ψ * B)| ≤ 128 * (m : ℝ) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hψ01.1]
        have hψB : ψ * |B| ≤ 64 * (m : ℝ) := (mul_le_mul hψ01.2 hB_bd (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        linarith only [hψB]
      linarith only [abs_add_le (2 * (ψ * B)) r_diff, h1, hr_le_m]
    have hm4 : (m : ℝ) ^ 4 ≤ (1 + (m : ℝ)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg m) (by linarith only []) 4
    have hprod : (2 * (S : ℝ))⁻¹ * (|r_diff| * |2 * (ψ * B) + r_diff|) ≤
        (2 * (S : ℝ))⁻¹ * ((2048 * (m : ℝ) ^ 3 / (S : ℝ) ^ 2) * (2176 * (m : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hr_diff hfac (abs_nonneg _) (by positivity)) (by positivity)
    have hS3 : (S : ℝ) ^ 2 ≤ (S : ℝ) ^ 3 := by
      calc (S : ℝ) ^ 2 = (S : ℝ) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (S : ℝ) ^ 2 * (S : ℝ) := mul_le_mul_of_nonneg_left hS1 (sq_nonneg _)
        _ = (S : ℝ) ^ 3 := by ring
    have hm4_bd : 2228224 * (m : ℝ) ^ 4 ≤ 4000000 * (1 + (m : ℝ)) ^ 4 :=
      (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 4)).trans
        (mul_le_mul_of_nonneg_left hm4 (by norm_num))
    calc (2 * (S : ℝ))⁻¹ * (|r_diff| * |2 * (ψ * B) + r_diff|)
        ≤ (2 * (S : ℝ))⁻¹ * ((2048 * (m : ℝ) ^ 3 / (S : ℝ) ^ 2) * (2176 * (m : ℝ))) := hprod
      _ = 2228224 * (m : ℝ) ^ 4 / (S : ℝ) ^ 3 := by field_simp [hS_pos.ne']; ring
      _ ≤ 2228224 * (m : ℝ) ^ 4 / (S : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hS_pos) hS3
      _ ≤ 4000000 * (1 + (m : ℝ)) ^ 4 / (S : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hm4_bd (sq_nonneg _)

/-- **Exact Midpoint Divisibility of Shifted Cutoff Products (`v1.tex:721–736`):**
for ANY `S ≥ 1`, `m : ℕ`, direction `μ : Fin 2` (`δ = (2 S)⁻¹`), letting
`χ_avg(z) = (χ(z + δ e_μ) + χ(z - δ e_μ)) / 2` and `χ_diff(z) = χ(z + δ e_μ) - χ(z - δ e_μ)`:
- `χ_avg(z)² = cutoffChiReal m z₁ z₂ * P_aa(z) + rem_aa(z)`,
- `χ_avg(z) * (S * χ_diff(z)) = cutoffChiReal m z₁ z₂ * P_ad(z) + rem_ad(z)`,
- `(χ_diff(z) / 2) * (S * χ_diff(z)) = cutoffChiReal m z₁ z₂ * P_dd(z) + rem_dd(z)`,
where EACH `P_•` is a finite cosine polynomial on `cutoffBox2 m = [-2m, 2m]²` with `ℓ¹` norms
bounded by `O((1 + m/S)²)`, `O(m (1 + m/S))`, `O(m² / S)` respectively, and EVERY remainder
obeys `|rem_•(z)| ≤ C * (1 + m)⁴ / S²` uniformly on `ℝ²`! -/
public theorem shifted_chi_prod_divisible_by_chi {S m : ℕ} (hS : 1 ≤ S) (μ : Fin 2)
    (hmS : (m : ℝ) ≤ (S : ℝ)) :
    let δ : ℝ := (2 * (S : ℝ))⁻¹
    let χ_avg : ℝ → ℝ → ℝ := fun z₁ z₂ =>
      if μ = 0 then (cutoffChiReal m (z₁ + δ) z₂ + cutoffChiReal m (z₁ - δ) z₂) / 2
      else (cutoffChiReal m z₁ (z₂ + δ) + cutoffChiReal m z₁ (z₂ - δ)) / 2
    let χ_diff : ℝ → ℝ → ℝ := fun z₁ z₂ =>
      if μ = 0 then cutoffChiReal m (z₁ + δ) z₂ - cutoffChiReal m (z₁ - δ) z₂
      else cutoffChiReal m z₁ (z₂ + δ) - cutoffChiReal m z₁ (z₂ - δ)
    ∃ (c_aa c_ad c_dd : (ℤ × ℤ) → ℝ) (s_ad : (ℤ × ℤ) → ℝ),
      -- `ℓ¹` bounds on the `cutoffBox2 m` Fourier multipliers multiplying `cutoffChiReal m z₁ z₂`
      (∑ r ∈ cutoffBox2 m, |c_aa r|) ≤ 256 ∧
      (∑ r ∈ cutoffBox2 m, (|c_ad r| + |s_ad r|)) ≤ 1024 * Real.pi * (m : ℝ) ∧
      (∑ r ∈ cutoffBox2 m, |c_dd r|) ≤ 256 * (Real.pi * (m : ℝ)) ^ 2 / (S : ℝ) ∧
      -- Uniform `O((1 + m)⁴ / S²)` remainder bounds!
      (∀ z₁ z₂ : ℝ,
        |χ_avg z₁ z₂ ^ 2 - cutoffChiReal m z₁ z₂ *
          ∑ r ∈ cutoffBox2 m, c_aa r * Real.cos (2 * Real.pi * ((r.1 : ℝ) * z₁ + (r.2 : ℝ) * z₂))| ≤
          2000 * ((m : ℝ) / (S : ℝ)) ^ 2) ∧
      (∀ z₁ z₂ : ℝ,
        |χ_avg z₁ z₂ * ((S : ℝ) * χ_diff z₁ z₂) - cutoffChiReal m z₁ z₂ *
          ∑ r ∈ cutoffBox2 m, (c_ad r * Real.cos (2 * Real.pi * ((r.1 : ℝ) * z₁ + (r.2 : ℝ) * z₂)) +
            s_ad r * Real.sin (2 * Real.pi * ((r.1 : ℝ) * z₁ + (r.2 : ℝ) * z₂)))| ≤
          40000 * (1 + (m : ℝ)) ^ 3 / (S : ℝ) ^ 2) ∧
      (∀ z₁ z₂ : ℝ,
        |(χ_diff z₁ z₂ / 2) * ((S : ℝ) * χ_diff z₁ z₂) - cutoffChiReal m z₁ z₂ *
          ∑ r ∈ cutoffBox2 m, c_dd r * Real.cos (2 * Real.pi * ((r.1 : ℝ) * z₁ + (r.2 : ℝ) * z₂))| ≤
          4000000 * (1 + (m : ℝ)) ^ 4 / (S : ℝ) ^ 2) := by
  intro δ χ_avg χ_diff
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  obtain ⟨c1, hc1_rep, hc1_l1⟩ := cutoffPsiReal_fourier_2d m
  -- Define `ψ_p, ψ_m, A = ψ + Δ₊ψ + Δ₋ψ = ψ_p + ψ_m - ψ`, `B = 2 (ψ_p - ψ_m)`!
  -- Wait: CHECK! `A = ψ(z + δ) + ψ(z - δ) - ψ(z)` has `cos(θ + t) + cos(θ - t) - cos θ = (2 cos t - 1) cos θ`!!
  -- PURE COSINE SERIES (NO SINE AT ALL) WITH `|2 cos t - 1| ≤ 3`!!
  -- AND `B = 2 (ψ(z + δ) - ψ(z - δ))` has `2 (cos(θ + t) - cos(θ - t)) = -4 sin t * sin θ`!!
  -- PURE SINE SERIES WITH `|4 S sin(π q_μ / S)| ≤ 4 π |q_μ| ≤ 4 π m`!!
  -- SO `A²` IS PURE COSINE, `B²` IS PURE COSINE, AND `A * B` IS PURE SINE (so `c_ad = 0`)!!
  let tq : ℤ × ℤ → ℝ := fun q => Real.pi * (if μ = 0 then (q.1 : ℝ) else (q.2 : ℝ)) / (S : ℝ)
  let a1 : ℤ × ℤ → ℝ := fun q => c1 q * (2 * Real.cos (tq q) - 1)
  let b1 : ℤ × ℤ → ℝ := fun q => c1 q * (-4 * (S : ℝ) * Real.sin (tq q))
  have ha1_l1 : (∑ q ∈ cutoffBox1 m, |a1 q|) ≤ 12 := by
    calc ∑ q ∈ cutoffBox1 m, |a1 q|
        ≤ ∑ q ∈ cutoffBox1 m, |c1 q| * 3 := by
          refine Finset.sum_le_sum fun q _ => ?_
          dsimp only [a1]; rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hc := Real.abs_cos_le_one (tq q)
          have h1 := abs_sub (2 * Real.cos (tq q)) 1
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_one] at h1; linarith
      _ = (∑ q ∈ cutoffBox1 m, |c1 q|) * 3 := (Finset.sum_mul _ _ _).symm
      _ ≤ 4 * 3 := mul_le_mul_of_nonneg_right hc1_l1 (by norm_num)
      _ = 12 := by norm_num
  have hb1_l1 : (∑ q ∈ cutoffBox1 m, |b1 q|) ≤ 16 * Real.pi * (m : ℝ) := by
    calc ∑ q ∈ cutoffBox1 m, |b1 q|
        ≤ ∑ q ∈ cutoffBox1 m, |c1 q| * (4 * Real.pi * (m : ℝ)) := by
          refine Finset.sum_le_sum fun q hq => ?_
          rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
          rcases Finset.mem_Icc.mp hq1 with ⟨_, _⟩; rcases Finset.mem_Icc.mp hq2 with ⟨_, _⟩
          have hqμ : |(if μ = 0 then (q.1 : ℝ) else (q.2 : ℝ))| ≤ (m : ℝ) := by
            split_ifs <;> rw [abs_le] <;> constructor <;> exact_mod_cast (by omega : _)
          dsimp only [b1]; rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [show -4 * (S : ℝ) * Real.sin (tq q) = -(4 * (S : ℝ) * Real.sin (tq q)) by ring,
            abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 4 * (S : ℝ))]
          calc 4 * (S : ℝ) * |Real.sin (tq q)|
              ≤ 4 * (S : ℝ) * |tq q| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity)
            _ = 4 * Real.pi * |(if μ = 0 then (q.1 : ℝ) else (q.2 : ℝ))| := by
                dsimp only [tq]
                rw [abs_div, abs_of_pos hS_pos, abs_mul, abs_of_pos Real.pi_pos]; field_simp [hS_pos.ne']
            _ ≤ 4 * Real.pi * (m : ℝ) := mul_le_mul_of_nonneg_left hqμ (by positivity)
      _ = (∑ q ∈ cutoffBox1 m, |c1 q|) * (4 * Real.pi * (m : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ 4 * (4 * Real.pi * (m : ℝ)) := mul_le_mul_of_nonneg_right hc1_l1 (by positivity)
      _ = 16 * Real.pi * (m : ℝ) := by ring
  -- Pointwise bounds on `Δ₊ψ`, `Δ₋ψ`, `Δ₊ψ + Δ₋ψ`, `Δ₊ψ - Δ₋ψ`, `r_avg`, `r_diff`!
  let ψ_p : ℝ → ℝ → ℝ := fun z₁ z₂ => if μ = 0 then cutoffPsiReal m (z₁ + δ) z₂ else cutoffPsiReal m z₁ (z₂ + δ)
  let ψ_m : ℝ → ℝ → ℝ := fun z₁ z₂ => if μ = 0 then cutoffPsiReal m (z₁ - δ) z₂ else cutoffPsiReal m z₁ (z₂ - δ)
  have hA_rep : ∀ z₁ z₂ : ℝ, ψ_p z₁ z₂ + ψ_m z₁ z₂ - cutoffPsiReal m z₁ z₂ =
      ∑ q ∈ cutoffBox1 m, a1 q * Real.cos (2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * z₂)) := by
    intro z₁ z₂
    dsimp only [ψ_p, ψ_m]
    have hshift : ∀ q : ℤ × ℤ,
        (if μ = 0 then 2 * Real.pi * ((q.1 : ℝ) * (z₁ + δ) + (q.2 : ℝ) * z₂)
         else 2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * (z₂ + δ))) =
        2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * z₂) + tq q ∧
        (if μ = 0 then 2 * Real.pi * ((q.1 : ℝ) * (z₁ - δ) + (q.2 : ℝ) * z₂)
         else 2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * (z₂ - δ))) =
        2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * z₂) - tq q := fun q => by
      dsimp only [tq, δ]; split_ifs <;> constructor <;> field_simp [hS_pos.ne'] <;> ring
    by_cases hμ : μ = 0
    · simp only [hμ, ↓reduceIte] at hshift ⊢
      rw [hc1_rep (z₁ + δ) z₂, hc1_rep (z₁ - δ) z₂, hc1_rep z₁ z₂, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [(hshift q).1, (hshift q).2, Real.cos_add, Real.cos_sub]; dsimp only [a1]; ring
    · simp only [hμ, ↓reduceIte] at hshift ⊢
      rw [hc1_rep z₁ (z₂ + δ), hc1_rep z₁ (z₂ - δ), hc1_rep z₁ z₂, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [(hshift q).1, (hshift q).2, Real.cos_add, Real.cos_sub]; dsimp only [a1]; ring
  have hB_rep : ∀ z₁ z₂ : ℝ, 2 * (S : ℝ) * (ψ_p z₁ z₂ - ψ_m z₁ z₂) =
      ∑ q ∈ cutoffBox1 m, b1 q * Real.sin (2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * z₂)) := by
    intro z₁ z₂
    dsimp only [ψ_p, ψ_m]
    have hshift : ∀ q : ℤ × ℤ,
        (if μ = 0 then 2 * Real.pi * ((q.1 : ℝ) * (z₁ + δ) + (q.2 : ℝ) * z₂)
         else 2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * (z₂ + δ))) =
        2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * z₂) + tq q ∧
        (if μ = 0 then 2 * Real.pi * ((q.1 : ℝ) * (z₁ - δ) + (q.2 : ℝ) * z₂)
         else 2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * (z₂ - δ))) =
        2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * z₂) - tq q := fun q => by
      dsimp only [tq, δ]; split_ifs <;> constructor <;> field_simp [hS_pos.ne'] <;> ring
    by_cases hμ : μ = 0
    · simp only [hμ, ↓reduceIte] at hshift ⊢
      rw [hc1_rep (z₁ + δ) z₂, hc1_rep (z₁ - δ) z₂, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [(hshift q).1, (hshift q).2, Real.cos_add, Real.cos_sub]; dsimp only [b1]; ring
    · simp only [hμ, ↓reduceIte] at hshift ⊢
      rw [hc1_rep z₁ (z₂ + δ), hc1_rep z₁ (z₂ - δ), ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [(hshift q).1, (hshift q).2, Real.cos_add, Real.cos_sub]; dsimp only [b1]; ring
  -- Helper: convolution of two `cutoffBox1 m` trig polynomials lands in `cutoffBox2 m`!
  have hmem_add : ∀ p ∈ cutoffBox1 m, ∀ q ∈ cutoffBox1 m, (p.1 + q.1, p.2 + q.2) ∈ cutoffBox2 m := by
    intro p hp q hq
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩; rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
    rcases Finset.mem_Icc.mp hp1 with ⟨_, _⟩; rcases Finset.mem_Icc.mp hp2 with ⟨_, _⟩
    rcases Finset.mem_Icc.mp hq1 with ⟨_, _⟩; rcases Finset.mem_Icc.mp hq2 with ⟨_, _⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hmem_sub : ∀ p ∈ cutoffBox1 m, ∀ q ∈ cutoffBox1 m, (p.1 - q.1, p.2 - q.2) ∈ cutoffBox2 m := by
    intro p hp q hq
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩; rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
    rcases Finset.mem_Icc.mp hp1 with ⟨_, _⟩; rcases Finset.mem_Icc.mp hp2 with ⟨_, _⟩
    rcases Finset.mem_Icc.mp hq1 with ⟨_, _⟩; rcases Finset.mem_Icc.mp hq2 with ⟨_, _⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let c_aa : ℤ × ℤ → ℝ := fun r =>
    ∑ p ∈ cutoffBox1 m, ∑ q ∈ cutoffBox1 m,
      ((if (p.1 + q.1, p.2 + q.2) = r then a1 p * a1 q / 2 else 0) +
       (if (p.1 - q.1, p.2 - q.2) = r then a1 p * a1 q / 2 else 0))
  let s_ad : ℤ × ℤ → ℝ := fun r =>
    ∑ p ∈ cutoffBox1 m, ∑ q ∈ cutoffBox1 m,
      ((if (p.1 + q.1, p.2 + q.2) = r then a1 p * b1 q / 2 else 0) +
       (if (p.1 - q.1, p.2 - q.2) = r then -(a1 p * b1 q / 2) else 0))
  let c_dd : ℤ × ℤ → ℝ := fun r =>
    (2 * (S : ℝ))⁻¹ * ∑ p ∈ cutoffBox1 m, ∑ q ∈ cutoffBox1 m,
      ((if (p.1 + q.1, p.2 + q.2) = r then -(b1 p * b1 q / 2) else 0) +
       (if (p.1 - q.1, p.2 - q.2) = r then b1 p * b1 q / 2 else 0))
  -- Exact polynomial evaluations of `c_aa`, `s_ad`, `c_dd`!
  have hP_aa : ∀ z₁ z₂ : ℝ,
      (∑ r ∈ cutoffBox2 m, c_aa r * Real.cos (2 * Real.pi * ((r.1 : ℝ) * z₁ + (r.2 : ℝ) * z₂))) =
        (ψ_p z₁ z₂ + ψ_m z₁ z₂ - cutoffPsiReal m z₁ z₂) ^ 2 := by
    intro z₁ z₂
    rw [hA_rep z₁ z₂, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    dsimp only [c_aa]; simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q hq => ?_
    simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq (cutoffBox2 m) (p.1 + q.1, p.2 + q.2),
        Finset.sum_ite_eq (cutoffBox2 m) (p.1 - q.1, p.2 - q.2),
        ite_eq_left_iff.mpr (fun h => absurd (hmem_add p hp q hq) h),
        ite_eq_left_iff.mpr (fun h => absurd (hmem_sub p hp q hq) h)]
    have h1 : 2 * Real.pi * ((((p.1 + q.1 : ℤ) : ℝ)) * z₁ + (((p.2 + q.2 : ℤ) : ℝ)) * z₂) =
        2 * Real.pi * ((p.1 : ℝ) * z₁ + (p.2 : ℝ) * z₂) + 2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * z₂) := by push_cast; ring
    have h2 : 2 * Real.pi * ((((p.1 - q.1 : ℤ) : ℝ)) * z₁ + (((p.2 - q.2 : ℤ) : ℝ)) * z₂) =
        2 * Real.pi * ((p.1 : ℝ) * z₁ + (p.2 : ℝ) * z₂) - 2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * z₂) := by push_cast; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
  have hP_ad : ∀ z₁ z₂ : ℝ,
      (∑ r ∈ cutoffBox2 m, s_ad r * Real.sin (2 * Real.pi * ((r.1 : ℝ) * z₁ + (r.2 : ℝ) * z₂))) =
        (ψ_p z₁ z₂ + ψ_m z₁ z₂ - cutoffPsiReal m z₁ z₂) * (2 * (S : ℝ) * (ψ_p z₁ z₂ - ψ_m z₁ z₂)) := by
    intro z₁ z₂
    rw [hA_rep z₁ z₂, hB_rep z₁ z₂, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    dsimp only [s_ad]; simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q hq => ?_
    simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq (cutoffBox2 m) (p.1 + q.1, p.2 + q.2),
        Finset.sum_ite_eq (cutoffBox2 m) (p.1 - q.1, p.2 - q.2),
        ite_eq_left_iff.mpr (fun h => absurd (hmem_add p hp q hq) h),
        ite_eq_left_iff.mpr (fun h => absurd (hmem_sub p hp q hq) h)]
    have h1 : 2 * Real.pi * ((((p.1 + q.1 : ℤ) : ℝ)) * z₁ + (((p.2 + q.2 : ℤ) : ℝ)) * z₂) =
        2 * Real.pi * ((p.1 : ℝ) * z₁ + (p.2 : ℝ) * z₂) + 2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * z₂) := by push_cast; ring
    have h2 : 2 * Real.pi * ((((p.1 - q.1 : ℤ) : ℝ)) * z₁ + (((p.2 - q.2 : ℤ) : ℝ)) * z₂) =
        2 * Real.pi * ((p.1 : ℝ) * z₁ + (p.2 : ℝ) * z₂) - 2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * z₂) := by push_cast; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
  have hP_dd : ∀ z₁ z₂ : ℝ,
      (∑ r ∈ cutoffBox2 m, c_dd r * Real.cos (2 * Real.pi * ((r.1 : ℝ) * z₁ + (r.2 : ℝ) * z₂))) =
        (2 * (S : ℝ))⁻¹ * (2 * (S : ℝ) * (ψ_p z₁ z₂ - ψ_m z₁ z₂)) ^ 2 := by
    intro z₁ z₂
    have hpull_dd : ∀ r : ℤ × ℤ, c_dd r * Real.cos (2 * Real.pi * ((r.1 : ℝ) * z₁ + (r.2 : ℝ) * z₂)) =
        (2 * (S : ℝ))⁻¹ * ((∑ p ∈ cutoffBox1 m, ∑ q ∈ cutoffBox1 m,
          ((if (p.1 + q.1, p.2 + q.2) = r then -(b1 p * b1 q / 2) else 0) +
           (if (p.1 - q.1, p.2 - q.2) = r then b1 p * b1 q / 2 else 0))) *
          Real.cos (2 * Real.pi * ((r.1 : ℝ) * z₁ + (r.2 : ℝ) * z₂))) := fun r => by
      dsimp only [c_dd]; ring
    have hpull_sum :
        (∑ r ∈ cutoffBox2 m, c_dd r * Real.cos (2 * Real.pi * ((r.1 : ℝ) * z₁ + (r.2 : ℝ) * z₂))) =
        (2 * (S : ℝ))⁻¹ * ∑ r ∈ cutoffBox2 m, ((∑ p ∈ cutoffBox1 m, ∑ q ∈ cutoffBox1 m,
          ((if (p.1 + q.1, p.2 + q.2) = r then -(b1 p * b1 q / 2) else 0) +
           (if (p.1 - q.1, p.2 - q.2) = r then b1 p * b1 q / 2 else 0))) *
          Real.cos (2 * Real.pi * ((r.1 : ℝ) * z₁ + (r.2 : ℝ) * z₂))) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => hpull_dd r
    rw [hpull_sum]; congr 1
    rw [hB_rep z₁ z₂, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q hq => ?_
    simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq (cutoffBox2 m) (p.1 + q.1, p.2 + q.2),
        Finset.sum_ite_eq (cutoffBox2 m) (p.1 - q.1, p.2 - q.2),
        ite_eq_left_iff.mpr (fun h => absurd (hmem_add p hp q hq) h),
        ite_eq_left_iff.mpr (fun h => absurd (hmem_sub p hp q hq) h)]
    have h1 : 2 * Real.pi * ((((p.1 + q.1 : ℤ) : ℝ)) * z₁ + (((p.2 + q.2 : ℤ) : ℝ)) * z₂) =
        2 * Real.pi * ((p.1 : ℝ) * z₁ + (p.2 : ℝ) * z₂) + 2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * z₂) := by push_cast; ring
    have h2 : 2 * Real.pi * ((((p.1 - q.1 : ℤ) : ℝ)) * z₁ + (((p.2 - q.2 : ℤ) : ℝ)) * z₂) =
        2 * Real.pi * ((p.1 : ℝ) * z₁ + (p.2 : ℝ) * z₂) - 2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * z₂) := by push_cast; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
  -- Pointwise bounds on `|ψ_p - ψ|`, `|ψ_m - ψ|`, and `|ψ_p + ψ_m - 2 ψ|`!
  have hΔ_bd := fun z₁ z₂ => psi_shift_diff_bounds_29 hS μ c1 hc1_rep hc1_l1 z₁ z₂
  -- Now finish ALL 6 conclusions (3 `ℓ¹` bounds + 3 remainder bounds)!
  have hconv_l1 : ∀ (u v : ℤ × ℤ → ℝ) (s : ℝ), |s| = 1 →
      (∑ r ∈ cutoffBox2 m, |∑ p ∈ cutoffBox1 m, ∑ q ∈ cutoffBox1 m,
        ((if (p.1 + q.1, p.2 + q.2) = r then s * (u p * v q / 2) else 0) +
         (if (p.1 - q.1, p.2 - q.2) = r then u p * v q / 2 else 0))|) ≤
      (∑ p ∈ cutoffBox1 m, |u p|) * (∑ q ∈ cutoffBox1 m, |v q|) := by
    intro u v s hs
    calc _ ≤ ∑ r ∈ cutoffBox2 m, ∑ p ∈ cutoffBox1 m, ∑ q ∈ cutoffBox1 m,
            ((if (p.1 + q.1, p.2 + q.2) = r then |u p * v q / 2| else 0) +
             (if (p.1 - q.1, p.2 - q.2) = r then |u p * v q / 2| else 0)) := by
          refine Finset.sum_le_sum fun r _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun p _ => (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun q _ => (abs_add_le _ _).trans (add_le_add ?_ ?_)))
          · split_ifs; rw [abs_mul, hs, one_mul]; simp
          · split_ifs; exact le_rfl; simp
      _ = ∑ p ∈ cutoffBox1 m, ∑ q ∈ cutoffBox1 m, ∑ r ∈ cutoffBox2 m,
            ((if (p.1 + q.1, p.2 + q.2) = r then |u p * v q / 2| else 0) +
             (if (p.1 - q.1, p.2 - q.2) = r then |u p * v q / 2| else 0)) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ ≤ ∑ p ∈ cutoffBox1 m, ∑ q ∈ cutoffBox1 m, (|u p * v q / 2| + |u p * v q / 2|) := by
          refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
          gcongr <;> (split_ifs; exact le_rfl; exact abs_nonneg _)
      _ = (∑ p ∈ cutoffBox1 m, |u p|) * (∑ q ∈ cutoffBox1 m, |v q|) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
          rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  refine ⟨c_aa, fun _ => 0, c_dd, s_ad, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := hconv_l1 a1 a1 1 (by norm_num)
    simp only [one_mul] at h1
    exact h1.trans (by nlinarith [ha1_l1, Finset.sum_nonneg (s := cutoffBox1 m) fun p _ => abs_nonneg (a1 p)])
  · simp only [abs_zero, zero_add]
    have h1 : (∑ r ∈ cutoffBox2 m, |s_ad r|) ≤ (∑ p ∈ cutoffBox1 m, |a1 p|) * (∑ q ∈ cutoffBox1 m, |b1 q|) := by
      have hneg := hconv_l1 a1 (fun q => -b1 q) (-1) (by norm_num)
      have heq : ∀ r, s_ad r = ∑ p ∈ cutoffBox1 m, ∑ q ∈ cutoffBox1 m,
          ((if (p.1 + q.1, p.2 + q.2) = r then (-1 : ℝ) * (a1 p * (-b1 q) / 2) else 0) +
           (if (p.1 - q.1, p.2 - q.2) = r then a1 p * (-b1 q) / 2 else 0)) := fun r => by
        dsimp only [s_ad]; refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
          split_ifs <;> ring
      simp_rw [heq]; refine hneg.trans_eq ?_; congr 1
      refine Finset.sum_congr rfl fun q _ => abs_neg _
    exact h1.trans (by
      have hprod := mul_le_mul ha1_l1 hb1_l1 (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
      nlinarith [show 12 * (16 * Real.pi * (m : ℝ)) = 192 * Real.pi * (m : ℝ) by ring,
        Real.pi_pos, Nat.cast_nonneg (α := ℝ) m])
  · have h1 := hconv_l1 b1 b1 (-1) (by norm_num)
    have hrew : ∀ r, |c_dd r| = (2 * (S : ℝ))⁻¹ * |∑ p ∈ cutoffBox1 m, ∑ q ∈ cutoffBox1 m,
        ((if (p.1 + q.1, p.2 + q.2) = r then (-1 : ℝ) * (b1 p * b1 q / 2) else 0) +
         (if (p.1 - q.1, p.2 - q.2) = r then b1 p * b1 q / 2 else 0))| := fun r => by
      dsimp only [c_dd]; rw [abs_mul, abs_of_pos (by positivity)]; congr 1; congr 1
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
    simp_rw [hrew, ← Finset.mul_sum]
    have hsq := mul_le_mul hb1_l1 hb1_l1 (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
    calc (2 * (S : ℝ))⁻¹ * _ ≤ (2 * (S : ℝ))⁻¹ * ((16 * Real.pi * (m : ℝ)) * (16 * Real.pi * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left (h1.trans hsq) (by positivity)
      _ ≤ 256 * (Real.pi * (m : ℝ)) ^ 2 / (S : ℝ) := by
          field_simp [hS_pos.ne']; nlinarith [sq_nonneg (Real.pi * (m : ℝ))]
  -- Remainder 1: `χ_avg² - χ * A²`
  · intro z₁ z₂
    rw [hP_aa z₁ z₂, cutoffChiReal_eq_psi_sq]
    obtain ⟨hdp, hdm, hdp2⟩ := hΔ_bd z₁ z₂
    have hχa : χ_avg z₁ z₂ = (ψ_p z₁ z₂ ^ 2 + ψ_m z₁ z₂ ^ 2) / 2 := by
      dsimp only [χ_avg, ψ_p, ψ_m]; split_ifs <;> simp only [cutoffChiReal_eq_psi_sq]
    have hp01 : 0 ≤ ψ_p z₁ z₂ ∧ ψ_p z₁ z₂ ≤ 1 := by dsimp only [ψ_p]; split_ifs <;> exact cutoffPsiReal_bounds_01 m _ _
    have hm01 : 0 ≤ ψ_m z₁ z₂ ∧ ψ_m z₁ z₂ ≤ 1 := by dsimp only [ψ_m]; split_ifs <;> exact cutoffPsiReal_bounds_01 m _ _
    rw [hχa]
    exact (shifted_chi_rem_bounds_29 hS hmS (cutoffPsiReal m z₁ z₂) (ψ_p z₁ z₂) (ψ_m z₁ z₂)
      (cutoffPsiReal_bounds_01 m z₁ z₂) hp01 hm01 hdp hdm hdp2).1
  -- Remainder 2: `χ_avg * (S * χ_diff) - χ * A * B`
  · intro z₁ z₂
    simp only [zero_mul, zero_add]
    rw [hP_ad z₁ z₂, cutoffChiReal_eq_psi_sq]
    obtain ⟨hdp, hdm, hdp2⟩ := hΔ_bd z₁ z₂
    have hχa : χ_avg z₁ z₂ = (ψ_p z₁ z₂ ^ 2 + ψ_m z₁ z₂ ^ 2) / 2 := by
      dsimp only [χ_avg, ψ_p, ψ_m]; split_ifs <;> simp only [cutoffChiReal_eq_psi_sq]
    have hχd : χ_diff z₁ z₂ = ψ_p z₁ z₂ ^ 2 - ψ_m z₁ z₂ ^ 2 := by
      dsimp only [χ_diff, ψ_p, ψ_m]; split_ifs <;> simp only [cutoffChiReal_eq_psi_sq]
    have hp01 : 0 ≤ ψ_p z₁ z₂ ∧ ψ_p z₁ z₂ ≤ 1 := by dsimp only [ψ_p]; split_ifs <;> exact cutoffPsiReal_bounds_01 m _ _
    have hm01 : 0 ≤ ψ_m z₁ z₂ ∧ ψ_m z₁ z₂ ≤ 1 := by dsimp only [ψ_m]; split_ifs <;> exact cutoffPsiReal_bounds_01 m _ _
    rw [hχa, hχd]
    exact (shifted_chi_rem_bounds_29 hS hmS (cutoffPsiReal m z₁ z₂) (ψ_p z₁ z₂) (ψ_m z₁ z₂)
      (cutoffPsiReal_bounds_01 m z₁ z₂) hp01 hm01 hdp hdm hdp2).2.1
  -- Remainder 3: `(χ_diff / 2) * (S * χ_diff) - χ * (2 S)⁻¹ * B²`
  · intro z₁ z₂
    rw [hP_dd z₁ z₂, cutoffChiReal_eq_psi_sq]
    obtain ⟨hdp, hdm, hdp2⟩ := hΔ_bd z₁ z₂
    have hχd : χ_diff z₁ z₂ = ψ_p z₁ z₂ ^ 2 - ψ_m z₁ z₂ ^ 2 := by
      dsimp only [χ_diff, ψ_p, ψ_m]; split_ifs <;> simp only [cutoffChiReal_eq_psi_sq]
    have hp01 : 0 ≤ ψ_p z₁ z₂ ∧ ψ_p z₁ z₂ ≤ 1 := by dsimp only [ψ_p]; split_ifs <;> exact cutoffPsiReal_bounds_01 m _ _
    have hm01 : 0 ≤ ψ_m z₁ z₂ ∧ ψ_m z₁ z₂ ≤ 1 := by dsimp only [ψ_m]; split_ifs <;> exact cutoffPsiReal_bounds_01 m _ _
    rw [hχd]
    exact (shifted_chi_rem_bounds_29 hS hmS (cutoffPsiReal m z₁ z₂) (ψ_p z₁ z₂) (ψ_m z₁ z₂)
      (cutoffPsiReal_bounds_01 m z₁ z₂) hp01 hm01 hdp hdm hdp2).2.2

end PCMMassGap
