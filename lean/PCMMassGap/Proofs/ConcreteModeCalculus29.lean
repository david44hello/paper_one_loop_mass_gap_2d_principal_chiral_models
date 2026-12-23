-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.HalfAnnulusAndCutoff
public import PCMMassGap.Proofs.CutoffTrigBounds
public import PCMMassGap.Proofs.DiscreteTrigAndParseval
public import PCMMassGap.Proofs.ScreeningAnalysisV8
public import PCMMassGap.Proofs.ConcreteScoreDeriv
public import PCMMassGap.Proofs.ConcreteScoreAlgebra29
public import PCMMassGap.Proofs.ConcreteFiveTermBridge29
public import PCMMassGap.Proofs.ConcreteModeAssembly29
public import PCMMassGap.Proofs.ConcreteCellResiduals29
public import PCMMassGap.Proofs.ConcreteCellDerivBounds29

/-!
# Section 2.1–2.3 Concrete Mode Calculus, Paired-Phase Cancellation, Band `B_lin`, & Sobolev `eq:res2`

Proves the four concrete mode-calculus / Fourier / Sobolev bridges for `physModeF` / `physModeG`
(`v1.tex:264–283, 515–770`) needed to instantiate `ConcreteModeEqDerivAndResBounds M T b`:

1. **Physical Mode `C^r`, Subcell `staggeredCellC1Norm R`, Oscillation, & Contact-Vector Mismatch:**
   - Exact `C^1, C^2, C^3` bounds (`64 π m`, `256 π² m²`, `1024 π³ m³`) and Lipschitz bound for
     `cutoffChiReal m` directly from `cutoffChiReal_fourier_2d`.
   - Exact identity `physContactU_eq_modeContactU` and `physContactV_eq_modeContactV`.
   - Exact mismatch bounds `centeredHalfStep_physModeF_sub_modeContactU_le` and
     `centeredHalfStep_physModeG_sub_modeContactV_le` (`O(m / p) + O(p² / (R L)²)`) using
     `DiscreteTrigAndParseval.abs_centered_sinc_sub_le`.
   - General `staggeredCellC1Norm R` and subcell oscillation bounds
     `staggeredCellC1Norm_subcell_grad_and_osc_le` (`O(M₂ / L)`), ready for instantiation to
     `physModeF` and `physModeG`.
2. **Exact Paired `σ ∈ Bool` Cancellation (`+sin(2θ) - sin(2θ) = 0`) for `eq:covclaim` & Terms 3–4:**
   - `paired_bool_avg_diff_cancel`: exact cancellation of the `2θ` double-frequency carrier in
     `∑ σ : Bool, B_{g_σ} (d_S f_σ)`, leaving pure `-2 p⁻³ S sin(2π k_μ / S) χ(z) χ(z + e_μ / S) [T_a, [A·k̂, T_a]]`!
   - `paired_bool_double_endpointAvgBracket_eq_zero`: exact pointwise vanishing
     `∑ σ : Bool, B_{g_σ} (B_{f_σ} A) = (0, 0)` at every single lattice edge!
   - `paired_bool_endpointAvgBracket_dS_physModeF_C1_le`: `staggeredCellC1Norm S` of the paired
     bracket field is `O((1 + m) / p²)` (zero `p`-oscillation loss!).
3. **Band-Limited `B_lin ≤ O(P(B) / M)` (`v1.tex:746–750`):**
   - `cutoffChiReal_sq_fourier_2d`: finite Fourier expansion of `(cutoffChiReal m)²` on `[-4m, 4m]²`
     with `ℓ¹` sum `≤ 256`.
   - `modeContact_inner_eq_zero_of_not_band`: all four inner products `U·U`, `V·V`, `V·U`, `U·V`
     vanish identically whenever `k - l ∉ [-4m, 4m]²` and `k + l ∉ [-4m, 4m]²` (`K_cut / π + 4 m < L`).
   - `bandNeighbors_card_and_freq_equiv`: `≤ 2 (8m + 1)²` neighbors per `k` with `p / 2 ≤ q ≤ 2 p`.
   - `halfAnnulus_inv_cube_sum_le`, `B_lin_band_bound_le`, & `B_lin_paired_amgm_bound_le`: exact
     band-limited `O((8m + 1)² v A / M_cut)` and paired AM-GM bounds (ZERO `√T` loss!).
4. **Discrete Parseval + 2D Discrete Sobolev for `eq:res2` (`v1.tex:515–537`):**
   - `physMode_sobolev_grid_L2_r1_r2`: fixed-grid frequency-weighted mode synthesis `L²` bounds
     `L⁻² ∑_c U_{r, c}² ≤ C_r K^{2 r - 2}` for `r = 1, 2`.
   - `res2_sum_sq_le_of_sobolev_and_riesz` & `discrete_rect_pointwise_le_telescoping`: combines
     Cauchy–Schwarz, Riesz `riesz_sum_sq_le`, and 2D discrete telescoping for `eq:res2`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-! ### 1. Exact `cutoffChiReal m` Derivatives, `physModeF`/`G` `C¹` & Subcell Oscillation, and Contact Mismatch -/

/-- The finite 2D Fourier box `[-2m, 2m]²` for `cutoffChiReal m`. -/
def cutoffBox2 (m : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(2 * (m : ℤ))) (2 * (m : ℤ)) ×ˢ Finset.Icc (-(2 * (m : ℤ))) (2 * (m : ℤ))

/-- The finite 2D Fourier box `[-4m, 4m]²` for `(cutoffChiReal m)²`. -/
def cutoffBox4 (m : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(4 * (m : ℤ))) (4 * (m : ℤ)) ×ˢ Finset.Icc (-(4 * (m : ℤ))) (4 * (m : ℤ))

/-- Exact equality `freq2PiNorm k = norm2Pi k` linking `OrderedScoreDerivations` and `PinnedCellExternalDefs`. -/
public lemma freq2PiNorm_eq_norm2Pi (k : ℤ × ℤ) : freq2PiNorm k = norm2Pi k := by
  unfold freq2PiNorm freq2PiNormSq freqNormSq norm2Pi
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- Lower frequency-norm bound for `k ∈ halfAnnulusInt M_cut K_cut` (`0 ≤ M_cut`). -/
public lemma mem_halfAnnulusInt_ge_M {M_cut K_cut : ℝ} (hM : 0 ≤ M_cut)
    {k : ℤ × ℤ} (hk : k ∈ halfAnnulusInt M_cut K_cut) :
    M_cut ≤ freq2PiNorm k ∧ k ≠ 0 := by
  have hann : k ∈ annulusInt M_cut K_cut := (Finset.mem_filter.mp hk).1
  rcases (Finset.mem_filter.mp hann).2 with ⟨hne, hlo, _⟩
  rw [freq2PiNorm_eq_norm2Pi]; unfold norm2Pi; unfold freqNormSq at hlo
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hlo' : M_cut / (2 * Real.pi) ≤ Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by
    rw [← Real.sqrt_sq (div_nonneg hM h2pi.le)]; exact Real.sqrt_le_sqrt hlo
  exact ⟨by have := (div_le_iff₀ h2pi).mp hlo'; linarith, hne⟩

/-- Upper frequency-norm bound for `k ∈ halfAnnulusInt M_cut K_cut` (`0 ≤ K_cut`). -/
public lemma mem_halfAnnulusInt_le_K {M_cut K_cut : ℝ} (hK : 0 ≤ K_cut)
    {k : ℤ × ℤ} (hk : k ∈ halfAnnulusInt M_cut K_cut) :
    freq2PiNorm k ≤ K_cut := by
  have hann : k ∈ annulusInt M_cut K_cut := (Finset.mem_filter.mp hk).1
  rcases (Finset.mem_filter.mp hann).2 with ⟨_, _, hhi⟩
  rw [freq2PiNorm_eq_norm2Pi]; unfold norm2Pi; unfold freqNormSq at hhi
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hhi' : Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ≤ K_cut / (2 * Real.pi) := by
    rw [← Real.sqrt_sq (div_nonneg hK h2pi.le)]; exact Real.sqrt_le_sqrt hhi
  have := (le_div_iff₀ h2pi).mp hhi'; linarith

/-- Exact `C^0, C^1, C^2, C^3` directional derivative formulas and bounds (`≤ 16 * (4π m)^r`)
for `cutoffChiReal m` along ANY unit/axis direction `(v₁, v₂)` with `|v₁| + |v₂| ≤ 1`, proved
directly from `cutoffChiReal_fourier_2d`! -/
public theorem cutoffChiReal_slice_deriv_bounds (m : ℕ) (z₁ z₂ v₁ v₂ : ℝ)
    (hv : |v₁| + |v₂| ≤ 1) :
    let φ : ℝ → ℝ := fun t => cutoffChiReal m (z₁ + t * v₁) (z₂ + t * v₂)
    ∃ φ₁ φ₂ φ₃ : ℝ → ℝ,
      (∀ t, HasDerivAt φ (φ₁ t) t) ∧
      (∀ t, HasDerivAt φ₁ (φ₂ t) t) ∧
      (∀ t, HasDerivAt φ₂ (φ₃ t) t) ∧
      (∀ t, 0 ≤ φ t ∧ φ t ≤ 1) ∧
      (∀ t, |φ₁ t| ≤ 64 * Real.pi * (m : ℝ)) ∧
      (∀ t, |φ₂ t| ≤ 256 * Real.pi ^ 2 * (m : ℝ) ^ 2) ∧
      (∀ t, |φ₃ t| ≤ 1024 * Real.pi ^ 3 * (m : ℝ) ^ 3) := by
  intro φ
  obtain ⟨c2, hc2_rep, hc2_l1⟩ := cutoffChiReal_fourier_2d m
  let ω : ℤ × ℤ → ℝ := fun q => 2 * Real.pi * ((q.1 : ℝ) * v₁ + (q.2 : ℝ) * v₂)
  let θ₀ : ℤ × ℤ → ℝ := fun q => 2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * z₂)
  let φ₁ : ℝ → ℝ := fun t =>
    ∑ q ∈ cutoffBox2 m, -(c2 q * ω q) * Real.sin (θ₀ q + ω q * t)
  let φ₂ : ℝ → ℝ := fun t =>
    ∑ q ∈ cutoffBox2 m, -(c2 q * ω q ^ 2) * Real.cos (θ₀ q + ω q * t)
  let φ₃ : ℝ → ℝ := fun t =>
    ∑ q ∈ cutoffBox2 m, (c2 q * ω q ^ 3) * Real.sin (θ₀ q + ω q * t)
  have hω_le : ∀ q ∈ cutoffBox2 m, |ω q| ≤ 4 * Real.pi * (m : ℝ) := by
    intro q hq
    rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
    rcases Finset.mem_Icc.mp hq1 with ⟨h1l, h1u⟩
    rcases Finset.mem_Icc.mp hq2 with ⟨h2l, h2u⟩
    have ha1 : |(q.1 : ℝ)| ≤ 2 * (m : ℝ) := by
      rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
    have ha2 : |(q.2 : ℝ)| ≤ 2 * (m : ℝ) := by
      rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
    dsimp only [ω]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have htri := abs_add_le ((q.1 : ℝ) * v₁) ((q.2 : ℝ) * v₂)
    rw [abs_mul, abs_mul] at htri
    have hsum : |(q.1 : ℝ)| * |v₁| + |(q.2 : ℝ)| * |v₂| ≤ 2 * (m : ℝ) * (|v₁| + |v₂|) := by
      have h1' := mul_le_mul_of_nonneg_right ha1 (abs_nonneg v₁)
      have h2' := mul_le_mul_of_nonneg_right ha2 (abs_nonneg v₂)
      linarith
    have hle1 : 2 * (m : ℝ) * (|v₁| + |v₂|) ≤ 2 * (m : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hcomb : |(q.1 : ℝ) * v₁ + (q.2 : ℝ) * v₂| ≤ 2 * (m : ℝ) := htri.trans (hsum.trans hle1)
    nlinarith [Real.pi_pos]
  have hφ_eq : ∀ t, φ t = ∑ q ∈ cutoffBox2 m, c2 q * Real.cos (θ₀ q + ω q * t) := by
    intro t
    dsimp only [φ]
    rw [hc2_rep (z₁ + t * v₁) (z₂ + t * v₂)]
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 2; dsimp only [θ₀, ω]; ring
  have hlin : ∀ q (t : ℝ), HasDerivAt (fun s : ℝ => θ₀ q + ω q * s) (ω q) t := fun q t => by
    have h1 : HasDerivAt (fun s : ℝ => ω q * s) (ω q * 1) t := (hasDerivAt_id t).const_mul (ω q)
    have h2 : HasDerivAt (fun s : ℝ => θ₀ q + ω q * s) (0 + ω q * 1) t :=
      (hasDerivAt_const t (θ₀ q)).add h1
    simpa only [zero_add, mul_one] using h2
  refine ⟨φ₁, φ₂, φ₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    have heq : φ = fun s => ∑ q ∈ cutoffBox2 m, c2 q * Real.cos (θ₀ q + ω q * s) := funext hφ_eq
    rw [heq]
    have hd := HasDerivAt.fun_sum (u := cutoffBox2 m)
      (A := fun q s => c2 q * Real.cos (θ₀ q + ω q * s))
      (A' := fun q => -(c2 q * ω q) * Real.sin (θ₀ q + ω q * t)) fun q _ => by
        have h1 := ((Real.hasDerivAt_cos (θ₀ q + ω q * t)).comp t (hlin q t)).const_mul (c2 q)
        have h2 : HasDerivAt (fun s => c2 q * Real.cos (θ₀ q + ω q * s))
            (c2 q * (-Real.sin (θ₀ q + ω q * t) * ω q)) t := h1
        convert h2 using 1; ring
    exact hd
  · intro t
    have hd := HasDerivAt.fun_sum (u := cutoffBox2 m)
      (A := fun q s => -(c2 q * ω q) * Real.sin (θ₀ q + ω q * s))
      (A' := fun q => -(c2 q * ω q ^ 2) * Real.cos (θ₀ q + ω q * t)) fun q _ => by
        have h1 := ((Real.hasDerivAt_sin (θ₀ q + ω q * t)).comp t (hlin q t)).const_mul (-(c2 q * ω q))
        have h2 : HasDerivAt (fun s => -(c2 q * ω q) * Real.sin (θ₀ q + ω q * s))
            (-(c2 q * ω q) * (Real.cos (θ₀ q + ω q * t) * ω q)) t := h1
        convert h2 using 1; ring
    exact hd
  · intro t
    have hd := HasDerivAt.fun_sum (u := cutoffBox2 m)
      (A := fun q s => -(c2 q * ω q ^ 2) * Real.cos (θ₀ q + ω q * s))
      (A' := fun q => (c2 q * ω q ^ 3) * Real.sin (θ₀ q + ω q * t)) fun q _ => by
        have h1 := ((Real.hasDerivAt_cos (θ₀ q + ω q * t)).comp t (hlin q t)).const_mul (-(c2 q * ω q ^ 2))
        have h2 : HasDerivAt (fun s => -(c2 q * ω q ^ 2) * Real.cos (θ₀ q + ω q * s))
            (-(c2 q * ω q ^ 2) * (-Real.sin (θ₀ q + ω q * t) * ω q)) t := h1
        convert h2 using 1; ring
    exact hd
  · intro t
    dsimp only [φ, cutoffChiReal]
    have hcos_le : ∀ x : ℝ, 0 ≤ 1 - (Real.cos x) ^ (2 * m) ∧ 1 - (Real.cos x) ^ (2 * m) ≤ 1 := by
      intro x
      have hc2 : 0 ≤ (Real.cos x) ^ (2 * m) ∧ (Real.cos x) ^ (2 * m) ≤ 1 := by
        rw [pow_mul]
        exact ⟨pow_nonneg (sq_nonneg _) m,
          pow_le_one₀ (sq_nonneg _) (by nlinarith [Real.neg_one_le_cos x, Real.cos_le_one x])⟩
      exact ⟨by linarith, by linarith⟩
    have h1 := hcos_le (Real.pi * (z₁ + t * v₁))
    have h2 := hcos_le (Real.pi * (z₂ + t * v₂))
    refine ⟨sq_nonneg _, ?_⟩
    have hprod_nn : 0 ≤ (1 - (Real.cos (Real.pi * (z₁ + t * v₁))) ^ (2 * m)) *
        (1 - (Real.cos (Real.pi * (z₂ + t * v₂))) ^ (2 * m)) := mul_nonneg h1.1 h2.1
    have hprod_le : (1 - (Real.cos (Real.pi * (z₁ + t * v₁))) ^ (2 * m)) *
        (1 - (Real.cos (Real.pi * (z₂ + t * v₂))) ^ (2 * m)) ≤ 1 := by nlinarith
    nlinarith
  · intro t
    calc |φ₁ t| ≤ ∑ q ∈ cutoffBox2 m, |-(c2 q * ω q) * Real.sin (θ₀ q + ω q * t)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ cutoffBox2 m, |c2 q| * (4 * Real.pi * (m : ℝ)) := by
          refine Finset.sum_le_sum fun q hq => ?_
          rw [abs_mul, abs_neg, abs_mul]
          calc |c2 q| * |ω q| * |Real.sin (θ₀ q + ω q * t)|
              ≤ |c2 q| * (4 * Real.pi * (m : ℝ)) * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hω_le q hq) (abs_nonneg _))
                  (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
            _ = |c2 q| * (4 * Real.pi * (m : ℝ)) := mul_one _
      _ = (∑ q ∈ cutoffBox2 m, |c2 q|) * (4 * Real.pi * (m : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ 16 * (4 * Real.pi * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hc2_l1 (by positivity)
      _ = 64 * Real.pi * (m : ℝ) := by ring
  · intro t
    calc |φ₂ t| ≤ ∑ q ∈ cutoffBox2 m, |-(c2 q * ω q ^ 2) * Real.cos (θ₀ q + ω q * t)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ cutoffBox2 m, |c2 q| * (4 * Real.pi * (m : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun q hq => ?_
          rw [abs_mul, abs_neg, abs_mul, abs_pow]
          have hw2 := pow_le_pow_left₀ (abs_nonneg _) (hω_le q hq) 2
          calc |c2 q| * |ω q| ^ 2 * |Real.cos (θ₀ q + ω q * t)|
              ≤ |c2 q| * (4 * Real.pi * (m : ℝ)) ^ 2 * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hw2 (abs_nonneg _))
                  (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
            _ = |c2 q| * (4 * Real.pi * (m : ℝ)) ^ 2 := mul_one _
      _ = (∑ q ∈ cutoffBox2 m, |c2 q|) * (4 * Real.pi * (m : ℝ)) ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ 16 * (4 * Real.pi * (m : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hc2_l1 (by positivity)
      _ = 256 * Real.pi ^ 2 * (m : ℝ) ^ 2 := by ring
  · intro t
    calc |φ₃ t| ≤ ∑ q ∈ cutoffBox2 m, |(c2 q * ω q ^ 3) * Real.sin (θ₀ q + ω q * t)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ cutoffBox2 m, |c2 q| * (4 * Real.pi * (m : ℝ)) ^ 3 := by
          refine Finset.sum_le_sum fun q hq => ?_
          rw [abs_mul, abs_mul, abs_pow]
          have hw3 := pow_le_pow_left₀ (abs_nonneg _) (hω_le q hq) 3
          calc |c2 q| * |ω q| ^ 3 * |Real.sin (θ₀ q + ω q * t)|
              ≤ |c2 q| * (4 * Real.pi * (m : ℝ)) ^ 3 * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hw3 (abs_nonneg _))
                  (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
            _ = |c2 q| * (4 * Real.pi * (m : ℝ)) ^ 3 := mul_one _
      _ = (∑ q ∈ cutoffBox2 m, |c2 q|) * (4 * Real.pi * (m : ℝ)) ^ 3 := (Finset.sum_mul _ _ _).symm
      _ ≤ 16 * (4 * Real.pi * (m : ℝ)) ^ 3 :=
          mul_le_mul_of_nonneg_right hc2_l1 (by positivity)
      _ = 1024 * Real.pi ^ 3 * (m : ℝ) ^ 3 := by ring

/-- Exact 1D mean-value Lipschitz bound from a global derivative bound `|φ'(t)| ≤ M`. -/
private lemma abs_sub_le_of_hasDerivAt_bound {φ φ' : ℝ → ℝ} {M : ℝ}
    (_hM : 0 ≤ M) (hd : ∀ t, HasDerivAt φ (φ' t) t) (hb : ∀ t, |φ' t| ≤ M) (a b : ℝ) :
    |φ b - φ a| ≤ M * |b - a| := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope φ φ' hab
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
    have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    have hmul : φ b - φ a = φ' c * (b - a) := by
      have := congrArg (· * (b - a)) hc
      simpa [div_mul_cancel₀ _ hne] using this.symm
    rw [hmul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hb c) (abs_nonneg _)
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope φ φ' hba
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
    have hne : a - b ≠ 0 := (sub_pos.mpr hba).ne'
    have hmul : φ a - φ b = φ' c * (a - b) := by
      have := congrArg (· * (a - b)) hc
      simpa [div_mul_cancel₀ _ hne] using this.symm
    rw [abs_sub_comm, abs_sub_comm b a, hmul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hb c) (abs_nonneg _)

/-- Exact global `ℓ¹`-Lipschitz bound for `cutoffChiReal m`:
`|cutoffChiReal m z₁' z₂' - cutoffChiReal m z₁ z₂| ≤ 64 * π * m * (|z₁' - z₁| + |z₂' - z₂|)`. -/
public lemma cutoffChiReal_lipschitz (m : ℕ) (z₁ z₂ z₁' z₂' : ℝ) :
    |cutoffChiReal m z₁' z₂' - cutoffChiReal m z₁ z₂| ≤
      64 * Real.pi * (m : ℝ) * (|z₁' - z₁| + |z₂' - z₂|) := by
  obtain ⟨φ₁, _, _, hd1, _, _, _, hb1, _, _⟩ :=
    cutoffChiReal_slice_deriv_bounds m z₁ z₂ 1 0 (by norm_num)
  obtain ⟨ψ₁, _, _, hd2, _, _, _, hb2, _, _⟩ :=
    cutoffChiReal_slice_deriv_bounds m z₁' z₂ 0 1 (by norm_num)
  have hstep1 : |cutoffChiReal m z₁' z₂ - cutoffChiReal m z₁ z₂| ≤
      64 * Real.pi * (m : ℝ) * |z₁' - z₁| := by
    have h := abs_sub_le_of_hasDerivAt_bound (by positivity) hd1 hb1 0 (z₁' - z₁)
    simpa [sub_zero] using h
  have hstep2 : |cutoffChiReal m z₁' z₂' - cutoffChiReal m z₁' z₂| ≤
      64 * Real.pi * (m : ℝ) * |z₂' - z₂| := by
    have h := abs_sub_le_of_hasDerivAt_bound (by positivity) hd2 hb2 0 (z₂' - z₂)
    simpa [sub_zero] using h
  have htri := abs_sub_le (cutoffChiReal m z₁' z₂') (cutoffChiReal m z₁' z₂) (cutoffChiReal m z₁ z₂)
  linarith

/-- Exact coincidence of `ConcreteCellResiduals29.physContactU` and `ConcreteModeAssembly29.modeContactU`. -/
public lemma physContactU_eq_modeContactU (M : PCMGroupRep) (L m : ℕ) {M_cut K_cut : ℝ}
    (i : OrderedModeIdx M M_cut K_cut) (idx : CellNoiseIdx M L) :
    physContactU M L m i idx = modeContactU L m i idx := by
  unfold physContactU modeContactU gridCutoff cutoffChiReal discreteRealModeOpp
    modePhaseFDeriv freqUnitDir
  have h1 : Real.pi * ((idx.1.1.1 : ℝ) / (L : ℝ)) = Real.pi * (idx.1.1.1 : ℝ) / (L : ℝ) := by ring
  have h2 : Real.pi * ((idx.1.2.1 : ℝ) / (L : ℝ)) = Real.pi * (idx.1.2.1 : ℝ) / (L : ℝ) := by ring
  have h3 : 2 * Real.pi * ((i.2.2.1.1 : ℝ) * ((idx.1.1.1 : ℝ) / (L : ℝ)) +
      (i.2.2.1.2 : ℝ) * ((idx.1.2.1 : ℝ) / (L : ℝ))) =
      2 * Real.pi * ((i.2.2.1.1 : ℝ) * (idx.1.1.1 : ℝ) +
      (i.2.2.1.2 : ℝ) * (idx.1.2.1 : ℝ)) / (L : ℝ) := by ring
  cases hσ : i.2.1 <;> by_cases ha : idx.2.2 = i.1 <;>
    simp only [ha, Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one, h1, h2, h3] <;> ring

/-- Exact coincidence of `ConcreteCellResiduals29.physContactV` and `ConcreteModeAssembly29.modeContactV`. -/
public lemma physContactV_eq_modeContactV (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (L m : ℕ) {M_cut K_cut : ℝ}
    (i : OrderedModeIdx M M_cut K_cut) (idx : CellNoiseIdx M L) :
    physContactV M T A₁ A₂ L m i idx = modeContactV T A₁ A₂ L m i idx := by
  unfold physContactV modeContactV gridCutoff cutoffChiReal discreteRealMode
    modePhaseGDeriv freqUnitDir physModeGColor modeCommMat
  rw [freq2PiNorm_eq_norm2Pi]
  have h1 : Real.pi * ((idx.1.1.1 : ℝ) / (L : ℝ)) = Real.pi * (idx.1.1.1 : ℝ) / (L : ℝ) := by ring
  have h2 : Real.pi * ((idx.1.2.1 : ℝ) / (L : ℝ)) = Real.pi * (idx.1.2.1 : ℝ) / (L : ℝ) := by ring
  have h3 : 2 * Real.pi * ((i.2.2.1.1 : ℝ) * ((idx.1.1.1 : ℝ) / (L : ℝ)) +
      (i.2.2.1.2 : ℝ) * ((idx.1.2.1 : ℝ) / (L : ℝ))) =
      2 * Real.pi * ((i.2.2.1.1 : ℝ) * (idx.1.1.1 : ℝ) +
      (i.2.2.1.2 : ℝ) * (idx.1.2.1 : ℝ)) / (L : ℝ) := by ring
  cases hσ : i.2.1 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, h1, h2, h3] <;> ring

/-- Elementary centered product-difference identity:
`S * (a₁ b₁ - a₀ b₀) = ((a₁ + a₀) / 2) * (S * (b₁ - b₀)) + (S * (a₁ - a₀)) * ((b₁ + b₀) / 2)`. -/
private lemma centered_prod_diff_eq (S a₁ a₀ b₁ b₀ : ℝ) :
    S * (a₁ * b₁ - a₀ * b₀) =
      ((a₁ + a₀) / 2) * (S * (b₁ - b₀)) + (S * (a₁ - a₀)) * ((b₁ + b₀) / 2) := by
  ring

/-- Exact centered difference of `modePhaseF`:
`S * (modePhaseF σ (θ + h) - modePhaseF σ (θ - h)) = (2 * S * sin h) * modePhaseFDeriv σ θ`. -/
public lemma centered_diff_modePhaseF (S θ h : ℝ) (σ : Bool) :
    S * (modePhaseF σ (θ + h) - modePhaseF σ (θ - h)) =
      (2 * S * Real.sin h) * modePhaseFDeriv σ θ := by
  cases σ <;> simp only [modePhaseF, modePhaseFDeriv, Bool.false_eq_true, ↓reduceIte]
  · rw [Real.cos_add, Real.cos_sub]; ring
  · rw [Real.sin_add, Real.sin_sub]; ring

/-- Exact centered difference of `modePhaseG`:
`S * (modePhaseG σ (θ + h) - modePhaseG σ (θ - h)) = (2 * S * sin h) * modePhaseGDeriv σ θ`. -/
public lemma centered_diff_modePhaseG (S θ h : ℝ) (σ : Bool) :
    S * (modePhaseG σ (θ + h) - modePhaseG σ (θ - h)) =
      (2 * S * Real.sin h) * modePhaseGDeriv σ θ := by
  cases σ <;> simp only [modePhaseG, modePhaseGDeriv, Bool.false_eq_true, ↓reduceIte]
  · rw [Real.sin_add, Real.sin_sub]; ring
  · rw [Real.cos_add, Real.cos_sub]; ring

/-- Exact contact-vector mismatch for `physModeFCont` (`v1.tex:264–283`):
`|(L⁻¹ * centeredHalfStepCornerCoords M S L T (physModeFCont M T m i) c (μ, b)) - modeContactU L m i (c, (μ, b))| ≤
  L⁻¹ * √2 * (64 π m / p + 32 π m / S + p² / (24 S²))` (zero if `b ≠ i.1`)! -/
public theorem centeredHalfStep_physModeF_sub_modeContactU_le
    (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    {M_cut K_cut : ℝ} (hM : 0 < M_cut)
    {S L m : ℕ} (hS : 1 ≤ S) (hL : 1 ≤ L)
    (i : OrderedModeIdx M M_cut K_cut) (c : Fin L × Fin L) (μ : Fin 2) (b : Fin M.dim) :
    let p := norm2Pi i.2.2.1
    |(L : ℝ)⁻¹ * centeredHalfStepCornerCoords M S L T (physModeFCont M T m i) c (μ, b) -
        modeContactU L m i (c, (μ, b))| ≤
      (if b = i.1 then 1 else 0) * (L : ℝ)⁻¹ * Real.sqrt 2 *
        (64 * Real.pi * (m : ℝ) / p + 32 * Real.pi * (m : ℝ) / (S : ℝ) +
          p ^ 2 / (24 * (S : ℝ) ^ 2)) := by
  intro p
  rw [← physContactU_eq_modeContactU M L m i (c, (μ, b))]
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hp_pos : 0 < p := by
    have hmem := (mem_halfAnnulusInt_ge_M hM.le i.2.2.2).1
    rw [freq2PiNorm_eq_norm2Pi] at hmem
    linarith
  have hk_ne : i.2.2.1 ≠ 0 := (mem_halfAnnulusInt_ge_M hM.le i.2.2.2).2
  let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ)
  let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
  let δ : ℝ := (2 * (S : ℝ))⁻¹
  let k := i.2.2.1
  let θ : ℝ := 2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * z₂)
  let k_μ : ℝ := if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ)
  let h_μ : ℝ := 2 * Real.pi * k_μ
  have hkm_le : |h_μ| ≤ p := by
    dsimp only [h_μ, k_μ, p, norm2Pi]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    split_ifs
    · calc |(k.1 : ℝ)| = Real.sqrt ((k.1 : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (k.2 : ℝ)])
    · calc |(k.2 : ℝ)| = Real.sqrt ((k.2 : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (k.1 : ℝ)])
  let χ_p : ℝ := if μ = 0 then cutoffChiReal m (z₁ + δ) z₂ else cutoffChiReal m z₁ (z₂ + δ)
  let χ_m : ℝ := if μ = 0 then cutoffChiReal m (z₁ - δ) z₂ else cutoffChiReal m z₁ (z₂ - δ)
  let χ_0 : ℝ := cutoffChiReal m z₁ z₂
  let φ_p : ℝ := modePhaseF i.2.1 (θ + h_μ / (2 * (S : ℝ)))
  let φ_m : ℝ := modePhaseF i.2.1 (θ - h_μ / (2 * (S : ℝ)))
  -- Factor `frobInner (T b) (T i.1) = if b = i.1 then 1 else 0`
  have hcoord : centeredHalfStepCornerCoords M S L T (physModeFCont M T m i) c (μ, b) =
      (if b = i.1 then 1 else 0) * (Real.sqrt 2 * p⁻¹ * ((S : ℝ) * (χ_p * φ_p - χ_m * φ_m))) := by
    unfold centeredHalfStepCornerCoords physModeFCont
    dsimp only
    have hsm : ∀ (α : ℝ), frobInner (T b) (((α : ℝ) : ℂ) • T i.1) = α * (if b = i.1 then 1 else 0) := by
      intro α
      unfold frobInner
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hor := horth b i.1; unfold frobInner at hor; rw [hor]
    by_cases hμ : μ = 0
    · simp only [hμ, ↓reduceIte]
      have harg_p : 2 * Real.pi * ((k.1 : ℝ) * (z₁ + δ) + (k.2 : ℝ) * z₂) =
          θ + h_μ / (2 * (S : ℝ)) := by dsimp only [θ, h_μ, k_μ, δ, k]; simp [hμ]; ring
      have harg_m : 2 * Real.pi * ((k.1 : ℝ) * (z₁ - δ) + (k.2 : ℝ) * z₂) =
          θ - h_μ / (2 * (S : ℝ)) := by dsimp only [θ, h_μ, k_μ, δ, k]; simp [hμ]; ring
      have hmat : ((S : ℝ) : ℂ) •
          (((Real.sqrt 2 * p⁻¹ * cutoffChiReal m (z₁ + δ) z₂ *
              modePhaseF i.2.1 (2 * Real.pi * ((k.1 : ℝ) * (z₁ + δ) + (k.2 : ℝ) * z₂)) : ℝ) : ℂ) • T i.1 -
           ((Real.sqrt 2 * p⁻¹ * cutoffChiReal m (z₁ - δ) z₂ *
              modePhaseF i.2.1 (2 * Real.pi * ((k.1 : ℝ) * (z₁ - δ) + (k.2 : ℝ) * z₂)) : ℝ) : ℂ) • T i.1) =
          (((Real.sqrt 2 * p⁻¹ * ((S : ℝ) * (χ_p * φ_p - χ_m * φ_m)) : ℝ) : ℂ)) • T i.1 := by
        rw [← sub_smul, smul_smul, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
        congr 2
        have hcp : cutoffChiReal m (z₁ + δ) z₂ = χ_p := by simp [χ_p, hμ]
        have hcm : cutoffChiReal m (z₁ - δ) z₂ = χ_m := by simp [χ_m, hμ]
        rw [hcp, hcm, harg_p, harg_m]; dsimp only [φ_p, φ_m]; ring
      change frobInner (T b) (((S : ℝ) : ℂ) • _) = _
      rw [hmat, hsm]; ring
    · simp only [hμ, ↓reduceIte]
      have harg_p : 2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * (z₂ + δ)) =
          θ + h_μ / (2 * (S : ℝ)) := by dsimp only [θ, h_μ, k_μ, δ, k]; simp [hμ]; ring
      have harg_m : 2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * (z₂ - δ)) =
          θ - h_μ / (2 * (S : ℝ)) := by dsimp only [θ, h_μ, k_μ, δ, k]; simp [hμ]; ring
      have hmat : ((S : ℝ) : ℂ) •
          (((Real.sqrt 2 * p⁻¹ * cutoffChiReal m z₁ (z₂ + δ) *
              modePhaseF i.2.1 (2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * (z₂ + δ))) : ℝ) : ℂ) • T i.1 -
           ((Real.sqrt 2 * p⁻¹ * cutoffChiReal m z₁ (z₂ - δ) *
              modePhaseF i.2.1 (2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * (z₂ - δ))) : ℝ) : ℂ) • T i.1) =
          (((Real.sqrt 2 * p⁻¹ * ((S : ℝ) * (χ_p * φ_p - χ_m * φ_m)) : ℝ) : ℂ)) • T i.1 := by
        rw [← sub_smul, smul_smul, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
        congr 2
        have hcp : cutoffChiReal m z₁ (z₂ + δ) = χ_p := by simp [χ_p, hμ]
        have hcm : cutoffChiReal m z₁ (z₂ - δ) = χ_m := by simp [χ_m, hμ]
        rw [hcp, hcm, harg_p, harg_m]; dsimp only [φ_p, φ_m]; ring
      change frobInner (T b) (((S : ℝ) : ℂ) • _) = _
      rw [hmat, hsm]; ring
  by_cases hbi : b = i.1
  · subst hbi
    rw [hcoord]
    have hU : physContactU M L m i (c, (μ, i.1)) =
        (L : ℝ)⁻¹ * Real.sqrt 2 * p⁻¹ * (χ_0 * (h_μ * modePhaseFDeriv i.2.1 θ)) := by
      unfold physContactU
      dsimp only
      have hkhat : (if μ = 0 then (k.1 : ℝ) / Real.sqrt (freqNormSq k)
          else (k.2 : ℝ) / Real.sqrt (freqNormSq k)) = p⁻¹ * h_μ := by
        dsimp only [p, norm2Pi, freqNormSq, h_μ, k_μ, k]
        have h2pi : (2 * Real.pi) ≠ 0 := by positivity
        have hsq_pos : 0 < Real.sqrt ((i.2.2.1.1 : ℝ) ^ 2 + (i.2.2.1.2 : ℝ) ^ 2) := by
          have : 0 < 2 * Real.pi * Real.sqrt ((i.2.2.1.1 : ℝ) ^ 2 + (i.2.2.1.2 : ℝ) ^ 2) := hp_pos
          nlinarith [Real.pi_pos]
        split_ifs <;> field_simp [h2pi, hsq_pos.ne']
      simp only [↓reduceIte, mul_one]
      change (L : ℝ)⁻¹ * Real.sqrt 2 * χ_0 * modePhaseFDeriv i.2.1 θ *
        (if μ = 0 then (k.1 : ℝ) / Real.sqrt (freqNormSq k)
         else (k.2 : ℝ) / Real.sqrt (freqNormSq k)) = _
      rw [hkhat]; ring
    rw [hU]
    simp only [↓reduceIte, one_mul]
    have hfact :
        (L : ℝ)⁻¹ * (Real.sqrt 2 * p⁻¹ * ((S : ℝ) * (χ_p * φ_p - χ_m * φ_m))) -
          (L : ℝ)⁻¹ * Real.sqrt 2 * p⁻¹ * (χ_0 * (h_μ * modePhaseFDeriv i.2.1 θ)) =
        (L : ℝ)⁻¹ * Real.sqrt 2 * p⁻¹ *
          (((χ_p + χ_m) / 2 - χ_0) * ((2 * (S : ℝ) * Real.sin (h_μ / (2 * (S : ℝ)))) * modePhaseFDeriv i.2.1 θ) +
           χ_0 * ((2 * (S : ℝ) * Real.sin (h_μ / (2 * (S : ℝ))) - h_μ) * modePhaseFDeriv i.2.1 θ) +
           ((S : ℝ) * (χ_p - χ_m)) * ((φ_p + φ_m) / 2)) := by
      have hprod := centered_prod_diff_eq (S : ℝ) χ_p χ_m φ_p φ_m
      have hdiff := centered_diff_modePhaseF (S : ℝ) θ (h_μ / (2 * (S : ℝ))) i.2.1
      rw [hprod, hdiff]; ring
    rw [hfact, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hL_pos),
        abs_of_nonneg (Real.sqrt_nonneg 2), abs_of_pos (inv_pos.mpr hp_pos)]
    -- Bound each of the 3 pieces cleanly
    have hχ_avg : |(χ_p + χ_m) / 2 - χ_0| ≤ 32 * Real.pi * (m : ℝ) / (S : ℝ) := by
      have hδ_pos : 0 < δ := by positivity
      have h1 : |χ_p - χ_0| ≤ 64 * Real.pi * (m : ℝ) * δ := by
        dsimp only [χ_p, χ_0]
        split_ifs
        · have hl := cutoffChiReal_lipschitz m z₁ z₂ (z₁ + δ) z₂
          rwa [add_sub_cancel_left, sub_self, abs_zero, add_zero, abs_of_pos hδ_pos] at hl
        · have hl := cutoffChiReal_lipschitz m z₁ z₂ z₁ (z₂ + δ)
          rwa [sub_self, abs_zero, zero_add, add_sub_cancel_left, abs_of_pos hδ_pos] at hl
      have h2 : |χ_m - χ_0| ≤ 64 * Real.pi * (m : ℝ) * δ := by
        dsimp only [χ_m, χ_0]
        split_ifs
        · have hl := cutoffChiReal_lipschitz m z₁ z₂ (z₁ - δ) z₂
          rwa [sub_sub_cancel_left, sub_self, abs_zero, add_zero, abs_neg, abs_of_pos hδ_pos] at hl
        · have hl := cutoffChiReal_lipschitz m z₁ z₂ z₁ (z₂ - δ)
          rwa [sub_self, abs_zero, zero_add, sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos] at hl
      have hrew : (χ_p + χ_m) / 2 - χ_0 = ((χ_p - χ_0) + (χ_m - χ_0)) / 2 := by ring
      rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have htri := abs_add_le (χ_p - χ_0) (χ_m - χ_0)
      have hδ_eq : 64 * Real.pi * (m : ℝ) * δ = 32 * Real.pi * (m : ℝ) / (S : ℝ) := by
        dsimp only [δ]; field_simp [hS_pos.ne']; ring
      linarith
    have hχ_diff : |(S : ℝ) * (χ_p - χ_m)| ≤ 64 * Real.pi * (m : ℝ) := by
      rw [abs_mul, abs_of_pos hS_pos]
      have hδ_pos : 0 < δ := by positivity
      have h1 : |χ_p - χ_m| ≤ 64 * Real.pi * (m : ℝ) * (2 * δ) := by
        dsimp only [χ_p, χ_m]
        split_ifs
        · have hl := cutoffChiReal_lipschitz m (z₁ - δ) z₂ (z₁ + δ) z₂
          have heq : |(z₁ + δ) - (z₁ - δ)| = 2 * δ := by
            rw [show (z₁ + δ) - (z₁ - δ) = 2 * δ by ring, abs_of_pos (by positivity)]
          rwa [heq, sub_self, abs_zero, add_zero] at hl
        · have hl := cutoffChiReal_lipschitz m z₁ (z₂ - δ) z₁ (z₂ + δ)
          have heq : |(z₂ + δ) - (z₂ - δ)| = 2 * δ := by
            rw [show (z₂ + δ) - (z₂ - δ) = 2 * δ by ring, abs_of_pos (by positivity)]
          rwa [heq, sub_self, abs_zero, zero_add] at hl
      have h2δ : (S : ℝ) * (64 * Real.pi * (m : ℝ) * (2 * δ)) = 64 * Real.pi * (m : ℝ) := by
        dsimp only [δ]; field_simp [hS_pos.ne']
      have hmul := mul_le_mul_of_nonneg_left h1 hS_pos.le
      linarith
    have hχ0_le : |χ_0| ≤ 1 := by
      have hb := (cutoffChiReal_slice_deriv_bounds m z₁ z₂ 0 0 (by norm_num)).choose_spec.choose_spec.choose_spec.2.2.2.1 0
      simp only [zero_mul, add_zero] at hb
      rw [abs_of_nonneg hb.1]; exact hb.2
    have hph_deriv : |modePhaseFDeriv i.2.1 θ| ≤ 1 := by
      cases i.2.1 <;> simp [modePhaseFDeriv, Real.abs_sin_le_one, Real.abs_cos_le_one]
    have hph_avg : |(φ_p + φ_m) / 2| ≤ 1 := by
      have hp1 : |φ_p| ≤ 1 := by
        dsimp only [φ_p]; cases i.2.1 <;> simp [modePhaseF, Real.abs_sin_le_one, Real.abs_cos_le_one]
      have hm1 : |φ_m| ≤ 1 := by
        dsimp only [φ_m]; cases i.2.1 <;> simp [modePhaseF, Real.abs_sin_le_one, Real.abs_cos_le_one]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_add_le φ_p φ_m]
    have hsinc_le : |2 * (S : ℝ) * Real.sin (h_μ / (2 * (S : ℝ)))| ≤ p :=
      (abs_centered_sinc_le hS_pos h_μ).trans hkm_le
    have hsinc_sub : |2 * (S : ℝ) * Real.sin (h_μ / (2 * (S : ℝ))) - h_μ| ≤ p ^ 3 / (24 * (S : ℝ) ^ 2) := by
      have h1 := abs_centered_sinc_sub_le hS_pos h_μ
      have h2 : |h_μ| ^ 3 ≤ p ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hkm_le 3
      exact h1.trans (div_le_div_of_nonneg_right h2 (by positivity))
    have hT1 : |((χ_p + χ_m) / 2 - χ_0) *
        ((2 * (S : ℝ) * Real.sin (h_μ / (2 * (S : ℝ)))) * modePhaseFDeriv i.2.1 θ)| ≤
        (32 * Real.pi * (m : ℝ) / (S : ℝ)) * p := by
      rw [abs_mul, abs_mul]
      have hmul1 : |2 * (S : ℝ) * Real.sin (h_μ / (2 * (S : ℝ)))| * |modePhaseFDeriv i.2.1 θ| ≤ p := by
        calc |2 * (S : ℝ) * Real.sin (h_μ / (2 * (S : ℝ)))| * |modePhaseFDeriv i.2.1 θ|
            ≤ p * 1 := mul_le_mul hsinc_le hph_deriv (abs_nonneg _) hp_pos.le
          _ = p := mul_one _
      exact mul_le_mul hχ_avg hmul1 (by positivity) (by positivity)
    have hT2 : |χ_0 * ((2 * (S : ℝ) * Real.sin (h_μ / (2 * (S : ℝ))) - h_μ) * modePhaseFDeriv i.2.1 θ)| ≤
        p ^ 3 / (24 * (S : ℝ) ^ 2) := by
      rw [abs_mul, abs_mul]
      have hmul1 : |2 * (S : ℝ) * Real.sin (h_μ / (2 * (S : ℝ))) - h_μ| * |modePhaseFDeriv i.2.1 θ| ≤
          p ^ 3 / (24 * (S : ℝ) ^ 2) := by
        calc _ ≤ (p ^ 3 / (24 * (S : ℝ) ^ 2)) * 1 :=
              mul_le_mul hsinc_sub hph_deriv (abs_nonneg _) (by positivity)
          _ = _ := mul_one _
      calc |χ_0| * (|2 * (S : ℝ) * Real.sin (h_μ / (2 * (S : ℝ))) - h_μ| * |modePhaseFDeriv i.2.1 θ|)
          ≤ 1 * (p ^ 3 / (24 * (S : ℝ) ^ 2)) :=
            mul_le_mul hχ0_le hmul1 (by positivity) zero_le_one
        _ = p ^ 3 / (24 * (S : ℝ) ^ 2) := one_mul _
    have hT3 : |((S : ℝ) * (χ_p - χ_m)) * ((φ_p + φ_m) / 2)| ≤ 64 * Real.pi * (m : ℝ) := by
      rw [abs_mul]
      calc |(S : ℝ) * (χ_p - χ_m)| * |(φ_p + φ_m) / 2|
          ≤ (64 * Real.pi * (m : ℝ)) * 1 :=
            mul_le_mul hχ_diff hph_avg (abs_nonneg _) (by positivity)
        _ = 64 * Real.pi * (m : ℝ) := mul_one _
    have hsum3 :
        |((χ_p + χ_m) / 2 - χ_0) * ((2 * (S : ℝ) * Real.sin (h_μ / (2 * (S : ℝ)))) * modePhaseFDeriv i.2.1 θ) +
         χ_0 * ((2 * (S : ℝ) * Real.sin (h_μ / (2 * (S : ℝ))) - h_μ) * modePhaseFDeriv i.2.1 θ) +
         ((S : ℝ) * (χ_p - χ_m)) * ((φ_p + φ_m) / 2)| ≤
        64 * Real.pi * (m : ℝ) + (32 * Real.pi * (m : ℝ) / (S : ℝ)) * p + p ^ 3 / (24 * (S : ℝ) ^ 2) := by
      have ha1 := abs_add_le
        (((χ_p + χ_m) / 2 - χ_0) * ((2 * (S : ℝ) * Real.sin (h_μ / (2 * (S : ℝ)))) * modePhaseFDeriv i.2.1 θ) +
         χ_0 * ((2 * (S : ℝ) * Real.sin (h_μ / (2 * (S : ℝ))) - h_μ) * modePhaseFDeriv i.2.1 θ))
        (((S : ℝ) * (χ_p - χ_m)) * ((φ_p + φ_m) / 2))
      have ha2 := abs_add_le
        (((χ_p + χ_m) / 2 - χ_0) * ((2 * (S : ℝ) * Real.sin (h_μ / (2 * (S : ℝ)))) * modePhaseFDeriv i.2.1 θ))
        (χ_0 * ((2 * (S : ℝ) * Real.sin (h_μ / (2 * (S : ℝ))) - h_μ) * modePhaseFDeriv i.2.1 θ))
      linarith
    have hmul_p := mul_le_mul_of_nonneg_left hsum3 (by positivity : 0 ≤ (L : ℝ)⁻¹ * Real.sqrt 2 * p⁻¹)
    have hrhs : (L : ℝ)⁻¹ * Real.sqrt 2 * p⁻¹ *
        (64 * Real.pi * (m : ℝ) + (32 * Real.pi * (m : ℝ) / (S : ℝ)) * p + p ^ 3 / (24 * (S : ℝ) ^ 2)) =
        (L : ℝ)⁻¹ * Real.sqrt 2 *
          (64 * Real.pi * (m : ℝ) / p + 32 * Real.pi * (m : ℝ) / (S : ℝ) +
            p ^ 2 / (24 * (S : ℝ) ^ 2)) := by
      field_simp [hp_pos.ne']
    linarith
  · rw [hcoord]
    have hU0 : physContactU M L m i (c, (μ, b)) = 0 := by simp [physContactU, hbi]
    simp [hbi, hU0]

/-- Exact contact-vector mismatch for `physModeGCont` (`v1.tex:264–283`):
`|(L⁻¹ * centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m i) c (μ, b)) - modeContactV T A₁ A₂ L m i (c, (μ, b))| ≤
  |frobInner (T b) (physModeGColor M T A₁ A₂ i)| * L⁻¹ * √2 * p⁻¹ * (64 π m / p + 32 π m / S + p² / (24 S²))`! -/
public theorem centeredHalfStep_physModeG_sub_modeContactV_le
    (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {M_cut K_cut : ℝ} (hM : 0 < M_cut)
    {S L m : ℕ} (hS : 1 ≤ S) (hL : 1 ≤ L)
    (i : OrderedModeIdx M M_cut K_cut) (c : Fin L × Fin L) (μ : Fin 2) (b : Fin M.dim) :
    let p := norm2Pi i.2.2.1
    |(L : ℝ)⁻¹ * centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m i) c (μ, b) -
        modeContactV T A₁ A₂ L m i (c, (μ, b))| ≤
      |frobInner (T b) (physModeGColor M T A₁ A₂ i)| * (L : ℝ)⁻¹ * Real.sqrt 2 * p⁻¹ *
        (64 * Real.pi * (m : ℝ) / p + 32 * Real.pi * (m : ℝ) / (S : ℝ) +
          p ^ 2 / (24 * (S : ℝ) ^ 2)) := by
  intro p
  rw [← physContactV_eq_modeContactV M T A₁ A₂ L m i (c, (μ, b))]
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hp_pos : 0 < p := by
    have hmem := (mem_halfAnnulusInt_ge_M hM.le i.2.2.2).1
    rw [freq2PiNorm_eq_norm2Pi] at hmem
    linarith
  let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ)
  let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
  let δ : ℝ := (2 * (S : ℝ))⁻¹
  let k := i.2.2.1
  let θ : ℝ := 2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * z₂)
  let k_μ : ℝ := if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ)
  let h_μ : ℝ := 2 * Real.pi * k_μ
  have hkm_le : |h_μ| ≤ p := by
    dsimp only [h_μ, k_μ, p, norm2Pi]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    split_ifs
    · calc |(k.1 : ℝ)| = Real.sqrt ((k.1 : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (k.2 : ℝ)])
    · calc |(k.2 : ℝ)| = Real.sqrt ((k.2 : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (k.1 : ℝ)])
  let χ_p : ℝ := if μ = 0 then cutoffChiReal m (z₁ + δ) z₂ else cutoffChiReal m z₁ (z₂ + δ)
  let χ_m : ℝ := if μ = 0 then cutoffChiReal m (z₁ - δ) z₂ else cutoffChiReal m z₁ (z₂ - δ)
  let χ_0 : ℝ := cutoffChiReal m z₁ z₂
  let φ_p : ℝ := modePhaseG i.2.1 (θ + h_μ / (2 * (S : ℝ)))
  let φ_m : ℝ := modePhaseG i.2.1 (θ - h_μ / (2 * (S : ℝ)))
  let col : ℝ := frobInner (T b) (physModeGColor M T A₁ A₂ i)
  have hcoord : centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m i) c (μ, b) =
      col * (Real.sqrt 2 * (p ^ 2)⁻¹ * ((S : ℝ) * (χ_p * φ_p - χ_m * φ_m))) := by
    unfold centeredHalfStepCornerCoords physModeGCont
    dsimp only
    have hsm : ∀ (α : ℝ), frobInner (T b) (((α : ℝ) : ℂ) • physModeGColor M T A₁ A₂ i) = α * col := by
      intro α
      unfold frobInner col
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rfl
    by_cases hμ : μ = 0
    · simp only [hμ, ↓reduceIte]
      have harg_p : 2 * Real.pi * ((k.1 : ℝ) * (z₁ + δ) + (k.2 : ℝ) * z₂) =
          θ + h_μ / (2 * (S : ℝ)) := by dsimp only [θ, h_μ, k_μ, δ, k]; simp [hμ]; ring
      have harg_m : 2 * Real.pi * ((k.1 : ℝ) * (z₁ - δ) + (k.2 : ℝ) * z₂) =
          θ - h_μ / (2 * (S : ℝ)) := by dsimp only [θ, h_μ, k_μ, δ, k]; simp [hμ]; ring
      have hmat : ((S : ℝ) : ℂ) •
          (((Real.sqrt 2 * (p ^ 2)⁻¹ * cutoffChiReal m (z₁ + δ) z₂ *
              modePhaseG i.2.1 (2 * Real.pi * ((k.1 : ℝ) * (z₁ + δ) + (k.2 : ℝ) * z₂)) : ℝ) : ℂ) •
              physModeGColor M T A₁ A₂ i -
           ((Real.sqrt 2 * (p ^ 2)⁻¹ * cutoffChiReal m (z₁ - δ) z₂ *
              modePhaseG i.2.1 (2 * Real.pi * ((k.1 : ℝ) * (z₁ - δ) + (k.2 : ℝ) * z₂)) : ℝ) : ℂ) •
              physModeGColor M T A₁ A₂ i) =
          (((Real.sqrt 2 * (p ^ 2)⁻¹ * ((S : ℝ) * (χ_p * φ_p - χ_m * φ_m)) : ℝ) : ℂ)) •
            physModeGColor M T A₁ A₂ i := by
        rw [← sub_smul, smul_smul, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
        congr 2
        have hcp : cutoffChiReal m (z₁ + δ) z₂ = χ_p := by simp [χ_p, hμ]
        have hcm : cutoffChiReal m (z₁ - δ) z₂ = χ_m := by simp [χ_m, hμ]
        rw [hcp, hcm, harg_p, harg_m]; dsimp only [φ_p, φ_m]; ring
      change frobInner (T b) (((S : ℝ) : ℂ) • _) = _
      rw [hmat, hsm]; ring
    · simp only [hμ, ↓reduceIte]
      have harg_p : 2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * (z₂ + δ)) =
          θ + h_μ / (2 * (S : ℝ)) := by dsimp only [θ, h_μ, k_μ, δ, k]; simp [hμ]; ring
      have harg_m : 2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * (z₂ - δ)) =
          θ - h_μ / (2 * (S : ℝ)) := by dsimp only [θ, h_μ, k_μ, δ, k]; simp [hμ]; ring
      have hmat : ((S : ℝ) : ℂ) •
          (((Real.sqrt 2 * (p ^ 2)⁻¹ * cutoffChiReal m z₁ (z₂ + δ) *
              modePhaseG i.2.1 (2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * (z₂ + δ))) : ℝ) : ℂ) •
              physModeGColor M T A₁ A₂ i -
           ((Real.sqrt 2 * (p ^ 2)⁻¹ * cutoffChiReal m z₁ (z₂ - δ) *
              modePhaseG i.2.1 (2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * (z₂ - δ))) : ℝ) : ℂ) •
              physModeGColor M T A₁ A₂ i) =
          (((Real.sqrt 2 * (p ^ 2)⁻¹ * ((S : ℝ) * (χ_p * φ_p - χ_m * φ_m)) : ℝ) : ℂ)) •
            physModeGColor M T A₁ A₂ i := by
        rw [← sub_smul, smul_smul, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
        congr 2
        have hcp : cutoffChiReal m z₁ (z₂ + δ) = χ_p := by simp [χ_p, hμ]
        have hcm : cutoffChiReal m z₁ (z₂ - δ) = χ_m := by simp [χ_m, hμ]
        rw [hcp, hcm, harg_p, harg_m]; dsimp only [φ_p, φ_m]; ring
      change frobInner (T b) (((S : ℝ) : ℂ) • _) = _
      rw [hmat, hsm]; ring
  rw [hcoord]
  have hV : physContactV M T A₁ A₂ L m i (c, (μ, b)) =
      col * ((L : ℝ)⁻¹ * Real.sqrt 2 * (p ^ 2)⁻¹ * (χ_0 * (h_μ * modePhaseGDeriv i.2.1 θ))) := by
    unfold physContactV
    dsimp only
    have hkhat : (if μ = 0 then (k.1 : ℝ) / Real.sqrt (freqNormSq k)
        else (k.2 : ℝ) / Real.sqrt (freqNormSq k)) = p⁻¹ * h_μ := by
      dsimp only [p, norm2Pi, freqNormSq, h_μ, k_μ, k]
      have h2pi : (2 * Real.pi) ≠ 0 := by positivity
      have hsq_pos : 0 < Real.sqrt ((i.2.2.1.1 : ℝ) ^ 2 + (i.2.2.1.2 : ℝ) ^ 2) := by
        have : 0 < 2 * Real.pi * Real.sqrt ((i.2.2.1.1 : ℝ) ^ 2 + (i.2.2.1.2 : ℝ) ^ 2) := hp_pos
        nlinarith [Real.pi_pos]
      split_ifs <;> field_simp [h2pi, hsq_pos.ne']
    change (L : ℝ)⁻¹ * Real.sqrt 2 * p⁻¹ * χ_0 * modePhaseGDeriv i.2.1 θ *
      (if μ = 0 then (k.1 : ℝ) / Real.sqrt (freqNormSq k)
       else (k.2 : ℝ) / Real.sqrt (freqNormSq k)) * col = _
    rw [hkhat]; ring
  rw [hV]
  have hfact :
      (L : ℝ)⁻¹ * (col * (Real.sqrt 2 * (p ^ 2)⁻¹ * ((S : ℝ) * (χ_p * φ_p - χ_m * φ_m)))) -
        col * ((L : ℝ)⁻¹ * Real.sqrt 2 * (p ^ 2)⁻¹ * (χ_0 * (h_μ * modePhaseGDeriv i.2.1 θ))) =
      col * (L : ℝ)⁻¹ * Real.sqrt 2 * (p ^ 2)⁻¹ *
        (((χ_p + χ_m) / 2 - χ_0) * ((2 * (S : ℝ) * Real.sin (h_μ / (2 * (S : ℝ)))) * modePhaseGDeriv i.2.1 θ) +
         χ_0 * ((2 * (S : ℝ) * Real.sin (h_μ / (2 * (S : ℝ))) - h_μ) * modePhaseGDeriv i.2.1 θ) +
         ((S : ℝ) * (χ_p - χ_m)) * ((φ_p + φ_m) / 2)) := by
    have hprod := centered_prod_diff_eq (S : ℝ) χ_p χ_m φ_p φ_m
    have hdiff := centered_diff_modePhaseG (S : ℝ) θ (h_μ / (2 * (S : ℝ))) i.2.1
    rw [hprod, hdiff]; ring
  rw [hfact, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hL_pos),
      abs_of_nonneg (Real.sqrt_nonneg 2), abs_of_pos (inv_pos.mpr (sq_pos_of_pos hp_pos))]
  -- Identical 3-piece estimate as `physModeF`
  have hχ_avg : |(χ_p + χ_m) / 2 - χ_0| ≤ 32 * Real.pi * (m : ℝ) / (S : ℝ) := by
    have hδ_pos : 0 < δ := by positivity
    have h1 : |χ_p - χ_0| ≤ 64 * Real.pi * (m : ℝ) * δ := by
      dsimp only [χ_p, χ_0]; split_ifs
      · have hl := cutoffChiReal_lipschitz m z₁ z₂ (z₁ + δ) z₂
        rwa [add_sub_cancel_left, sub_self, abs_zero, add_zero, abs_of_pos hδ_pos] at hl
      · have hl := cutoffChiReal_lipschitz m z₁ z₂ z₁ (z₂ + δ)
        rwa [sub_self, abs_zero, zero_add, add_sub_cancel_left, abs_of_pos hδ_pos] at hl
    have h2 : |χ_m - χ_0| ≤ 64 * Real.pi * (m : ℝ) * δ := by
      dsimp only [χ_m, χ_0]; split_ifs
      · have hl := cutoffChiReal_lipschitz m z₁ z₂ (z₁ - δ) z₂
        rwa [sub_sub_cancel_left, sub_self, abs_zero, add_zero, abs_neg, abs_of_pos hδ_pos] at hl
      · have hl := cutoffChiReal_lipschitz m z₁ z₂ z₁ (z₂ - δ)
        rwa [sub_self, abs_zero, zero_add, sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos] at hl
    have hrew : (χ_p + χ_m) / 2 - χ_0 = ((χ_p - χ_0) + (χ_m - χ_0)) / 2 := by ring
    rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hδ_eq : 64 * Real.pi * (m : ℝ) * δ = 32 * Real.pi * (m : ℝ) / (S : ℝ) := by
      dsimp only [δ]; field_simp [hS_pos.ne']; ring
    linarith [abs_add_le (χ_p - χ_0) (χ_m - χ_0)]
  have hχ_diff : |(S : ℝ) * (χ_p - χ_m)| ≤ 64 * Real.pi * (m : ℝ) := by
    rw [abs_mul, abs_of_pos hS_pos]
    have hδ_pos : 0 < δ := by positivity
    have h1 : |χ_p - χ_m| ≤ 64 * Real.pi * (m : ℝ) * (2 * δ) := by
      dsimp only [χ_p, χ_m]; split_ifs
      · have hl := cutoffChiReal_lipschitz m (z₁ - δ) z₂ (z₁ + δ) z₂
        have heq : |(z₁ + δ) - (z₁ - δ)| = 2 * δ := by
          rw [show (z₁ + δ) - (z₁ - δ) = 2 * δ by ring, abs_of_pos (by positivity)]
        rwa [heq, sub_self, abs_zero, add_zero] at hl
      · have hl := cutoffChiReal_lipschitz m z₁ (z₂ - δ) z₁ (z₂ + δ)
        have heq : |(z₂ + δ) - (z₂ - δ)| = 2 * δ := by
          rw [show (z₂ + δ) - (z₂ - δ) = 2 * δ by ring, abs_of_pos (by positivity)]
        rwa [heq, sub_self, abs_zero, zero_add] at hl
    have h2δ : (S : ℝ) * (64 * Real.pi * (m : ℝ) * (2 * δ)) = 64 * Real.pi * (m : ℝ) := by
      dsimp only [δ]; field_simp [hS_pos.ne']
    linarith [mul_le_mul_of_nonneg_left h1 hS_pos.le]
  have hχ0_le : |χ_0| ≤ 1 := by
    have hb := (cutoffChiReal_slice_deriv_bounds m z₁ z₂ 0 0 (by norm_num)).choose_spec.choose_spec.choose_spec.2.2.2.1 0
    simp only [zero_mul, add_zero] at hb
    rw [abs_of_nonneg hb.1]; exact hb.2
  have hph_deriv : |modePhaseGDeriv i.2.1 θ| ≤ 1 := by
    cases i.2.1 <;> simp [modePhaseGDeriv, Real.abs_sin_le_one, Real.abs_cos_le_one]
  have hph_avg : |(φ_p + φ_m) / 2| ≤ 1 := by
    have hp1 : |φ_p| ≤ 1 := by
      dsimp only [φ_p]; cases i.2.1 <;> simp [modePhaseG, Real.abs_sin_le_one, Real.abs_cos_le_one]
    have hm1 : |φ_m| ≤ 1 := by
      dsimp only [φ_m]; cases i.2.1 <;> simp [modePhaseG, Real.abs_sin_le_one, Real.abs_cos_le_one]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le φ_p φ_m]
  have hsinc_le : |2 * (S : ℝ) * Real.sin (h_μ / (2 * (S : ℝ)))| ≤ p :=
    (abs_centered_sinc_le hS_pos h_μ).trans hkm_le
  have hsinc_sub : |2 * (S : ℝ) * Real.sin (h_μ / (2 * (S : ℝ))) - h_μ| ≤ p ^ 3 / (24 * (S : ℝ) ^ 2) :=
    (abs_centered_sinc_sub_le hS_pos h_μ).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hkm_le 3) (by positivity))
  have hsum3 :
      |((χ_p + χ_m) / 2 - χ_0) * ((2 * (S : ℝ) * Real.sin (h_μ / (2 * (S : ℝ)))) * modePhaseGDeriv i.2.1 θ) +
       χ_0 * ((2 * (S : ℝ) * Real.sin (h_μ / (2 * (S : ℝ))) - h_μ) * modePhaseGDeriv i.2.1 θ) +
       ((S : ℝ) * (χ_p - χ_m)) * ((φ_p + φ_m) / 2)| ≤
      64 * Real.pi * (m : ℝ) + (32 * Real.pi * (m : ℝ) / (S : ℝ)) * p + p ^ 3 / (24 * (S : ℝ) ^ 2) := by
    have hT1 : |((χ_p + χ_m) / 2 - χ_0) *
        ((2 * (S : ℝ) * Real.sin (h_μ / (2 * (S : ℝ)))) * modePhaseGDeriv i.2.1 θ)| ≤
        (32 * Real.pi * (m : ℝ) / (S : ℝ)) * p := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul hχ_avg
        (by calc _ ≤ p * 1 := mul_le_mul hsinc_le hph_deriv (abs_nonneg _) hp_pos.le
              _ = p := mul_one _)
        (by positivity) (by positivity)
    have hT2 : |χ_0 * ((2 * (S : ℝ) * Real.sin (h_μ / (2 * (S : ℝ))) - h_μ) * modePhaseGDeriv i.2.1 θ)| ≤
        p ^ 3 / (24 * (S : ℝ) ^ 2) := by
      rw [abs_mul, abs_mul]
      calc _ ≤ 1 * ((p ^ 3 / (24 * (S : ℝ) ^ 2)) * 1) :=
            mul_le_mul hχ0_le (mul_le_mul hsinc_sub hph_deriv (abs_nonneg _) (by positivity))
              (by positivity) zero_le_one
        _ = _ := by ring
    have hT3 : |((S : ℝ) * (χ_p - χ_m)) * ((φ_p + φ_m) / 2)| ≤ 64 * Real.pi * (m : ℝ) := by
      rw [abs_mul]
      calc _ ≤ (64 * Real.pi * (m : ℝ)) * 1 := mul_le_mul hχ_diff hph_avg (abs_nonneg _) (by positivity)
        _ = _ := mul_one _
    have ha1 := abs_add_le
      (((χ_p + χ_m) / 2 - χ_0) * ((2 * (S : ℝ) * Real.sin (h_μ / (2 * (S : ℝ)))) * modePhaseGDeriv i.2.1 θ) +
       χ_0 * ((2 * (S : ℝ) * Real.sin (h_μ / (2 * (S : ℝ))) - h_μ) * modePhaseGDeriv i.2.1 θ))
      (((S : ℝ) * (χ_p - χ_m)) * ((φ_p + φ_m) / 2))
    have ha2 := abs_add_le
      (((χ_p + χ_m) / 2 - χ_0) * ((2 * (S : ℝ) * Real.sin (h_μ / (2 * (S : ℝ)))) * modePhaseGDeriv i.2.1 θ))
      (χ_0 * ((2 * (S : ℝ) * Real.sin (h_μ / (2 * (S : ℝ))) - h_μ) * modePhaseGDeriv i.2.1 θ))
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum3
    (by positivity : 0 ≤ |col| * (L : ℝ)⁻¹ * Real.sqrt 2 * (p ^ 2)⁻¹)
  have hrhs : |col| * (L : ℝ)⁻¹ * Real.sqrt 2 * (p ^ 2)⁻¹ *
      (64 * Real.pi * (m : ℝ) + (32 * Real.pi * (m : ℝ) / (S : ℝ)) * p + p ^ 3 / (24 * (S : ℝ) ^ 2)) =
      |col| * (L : ℝ)⁻¹ * Real.sqrt 2 * p⁻¹ *
        (64 * Real.pi * (m : ℝ) / p + 32 * Real.pi * (m : ℝ) / (S : ℝ) +
          p ^ 2 / (24 * (S : ℝ) ^ 2)) := by
    field_simp [hp_pos.ne']
  linarith

/-- Helper: `finsetSupNonneg s f ≤ B` if `0 ≤ B` and `∀ x ∈ s, f x ≤ B`. -/
private lemma finsetSupNonneg_le {α : Type*} (s : Finset α) (f : α → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ x ∈ s, f x ≤ B) :
    finsetSupNonneg s f ≤ B := by
  unfold finsetSupNonneg
  split_ifs with h
  · exact max_le hB (Finset.sup'_le h f hf)
  · exact hB

/-- Helper: `Real.sqrt (frobNormSq (((α : ℝ) : ℂ) • X)) = |α| * Real.sqrt (frobNormSq X)`. -/
private lemma sqrt_frobNormSq_real_smul {N : ℕ} (α : ℝ) (X : Matrix (Fin N) (Fin N) ℂ) :
    Real.sqrt (frobNormSq (((α : ℝ) : ℂ) • X)) = |α| * Real.sqrt (frobNormSq X) := by
  have hsq : frobNormSq (((α : ℝ) : ℂ) • X) = α ^ 2 * frobNormSq X := by
    unfold frobNormSq frobInner
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    have hmul : ((α : ℂ) * ((α : ℂ) * (Xᴴ * X).trace)) = (((α ^ 2 : ℝ) : ℂ) * (Xᴴ * X).trace) := by
      push_cast; ring
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hsq, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq_eq_abs]

/-- General `staggeredCellC1Norm S` bound for ANY scalar-times-constant-matrix edge field
`(f₁(p) • X, f₂(p) • X)` with pointwise sup `M₀` and unit-step difference `M₁ / S`! -/
public lemma staggeredCellC1Norm_smul_le {N : ℕ} (S : ℕ)
    (f₁ f₂ : LatticeSite → ℝ) (X : Matrix (Fin N) (Fin N) ℂ)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h0_1 : ∀ p ∈ cellHorizEdges S, |f₁ p| ≤ M₀)
    (h0_2 : ∀ p ∈ cellVertEdges S, |f₂ p| ≤ M₀)
    (h1_1x : ∀ p ∈ validGridNeighbors (cellHorizEdges S) (1, 0), (S : ℝ) * |f₁ (p.1 + 1, p.2) - f₁ p| ≤ M₁)
    (h1_1y : ∀ p ∈ validGridNeighbors (cellHorizEdges S) (0, 1), (S : ℝ) * |f₁ (p.1, p.2 + 1) - f₁ p| ≤ M₁)
    (h1_2x : ∀ p ∈ validGridNeighbors (cellVertEdges S) (1, 0), (S : ℝ) * |f₂ (p.1 + 1, p.2) - f₂ p| ≤ M₁)
    (h1_2y : ∀ p ∈ validGridNeighbors (cellVertEdges S) (0, 1), (S : ℝ) * |f₂ (p.1, p.2 + 1) - f₂ p| ≤ M₁) :
    staggeredCellC1Norm S (fun p => ((f₁ p : ℝ) : ℂ) • X) (fun p => ((f₂ p : ℝ) : ℂ) • X) ≤
      (2 * M₀ + 4 * M₁) * Real.sqrt (frobNormSq X) := by
  unfold staggeredCellC1Norm
  set nX := Real.sqrt (frobNormSq X)
  have hnX : 0 ≤ nX := Real.sqrt_nonneg _
  have hA : finsetSupNonneg (cellHorizEdges S) (fun p => Real.sqrt (frobNormSq (((f₁ p : ℝ) : ℂ) • X))) ≤ M₀ * nX :=
    finsetSupNonneg_le _ _ (mul_nonneg hM₀ hnX) fun p hp => by
      rw [sqrt_frobNormSq_real_smul]; exact mul_le_mul_of_nonneg_right (h0_1 p hp) hnX
  have hB : finsetSupNonneg (cellVertEdges S) (fun p => Real.sqrt (frobNormSq (((f₂ p : ℝ) : ℂ) • X))) ≤ M₀ * nX :=
    finsetSupNonneg_le _ _ (mul_nonneg hM₀ hnX) fun p hp => by
      rw [sqrt_frobNormSq_real_smul]; exact mul_le_mul_of_nonneg_right (h0_2 p hp) hnX
  have hdiff_le : ∀ (s : Finset LatticeSite) (g : LatticeSite → ℝ) (δ : LatticeSite),
      (∀ p ∈ s, (S : ℝ) * |g (p.1 + δ.1, p.2 + δ.2) - g p| ≤ M₁) →
      (S : ℝ) * finsetSupNonneg s (fun p => Real.sqrt (frobNormSq
        (((g (p.1 + δ.1, p.2 + δ.2) : ℝ) : ℂ) • X - ((g p : ℝ) : ℂ) • X))) ≤ M₁ * nX := by
    intro s g δ hbd
    by_cases hS0 : S = 0
    · subst hS0; simp [mul_nonneg hM₁ hnX]
    · have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS0
      have hsup : finsetSupNonneg s (fun p => Real.sqrt (frobNormSq
          (((g (p.1 + δ.1, p.2 + δ.2) : ℝ) : ℂ) • X - ((g p : ℝ) : ℂ) • X))) ≤ (M₁ / (S : ℝ)) * nX :=
        finsetSupNonneg_le _ _ (mul_nonneg (div_nonneg hM₁ hS_pos.le) hnX) fun p hp => by
          rw [← sub_smul, ← Complex.ofReal_sub, sqrt_frobNormSq_real_smul]
          have h1 : |g (p.1 + δ.1, p.2 + δ.2) - g p| ≤ M₁ / (S : ℝ) :=
            (le_div_iff₀ hS_pos).mpr (by linarith [hbd p hp])
          exact mul_le_mul_of_nonneg_right h1 hnX
      have hmul := mul_le_mul_of_nonneg_left hsup hS_pos.le
      have hrw : (S : ℝ) * ((M₁ / (S : ℝ)) * nX) = M₁ * nX := by field_simp [hS_pos.ne']
      linarith
  have hC1 := hdiff_le (validGridNeighbors (cellHorizEdges S) (1, 0)) f₁ (1, 0)
    (fun p hp => by simpa using h1_1x p hp)
  have hC2 := hdiff_le (validGridNeighbors (cellHorizEdges S) (0, 1)) f₁ (0, 1)
    (fun p hp => by simpa using h1_1y p hp)
  have hC3 := hdiff_le (validGridNeighbors (cellVertEdges S) (1, 0)) f₂ (1, 0)
    (fun p hp => by simpa using h1_2x p hp)
  have hC4 := hdiff_le (validGridNeighbors (cellVertEdges S) (0, 1)) f₂ (0, 1)
    (fun p hp => by simpa using h1_2y p hp)
  dsimp only at hC1 hC2 hC3 hC4
  simp only [add_zero] at hC1 hC2 hC3 hC4
  rw [mul_add, mul_add, mul_add]
  linarith

/-- General subcell `staggeredCellC1Norm R` AND subcell oscillation bound against ANY constant
anchor `(a₁ • X, a₂ • X)` matching `∂_μ ψ` at the subcell corner `z_c = (c₁/L, c₂/L)` up to
`O(M₂ / L)` (applies directly to `physModeF` and `physModeG` and `centeredHalfStepCornerCoords`)! -/
public theorem staggeredCellC1Norm_subcell_grad_and_osc_le {N : ℕ}
    {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L) (c : Fin L × Fin L)
    (ψ : ℝ → ℝ → ℝ) (X : Matrix (Fin N) (Fin N) ℂ)
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (h1x : ∀ z₁ z₂ h, |ψ (z₁ + h) z₂ - ψ z₁ z₂| ≤ M₁ * |h|)
    (h1y : ∀ z₁ z₂ h, |ψ z₁ (z₂ + h) - ψ z₁ z₂| ≤ M₁ * |h|)
    (h2x_x : ∀ z₁ z₂ h₁ h₂,
      |(ψ (z₁ + h₁ + h₂) z₂ - ψ (z₁ + h₂) z₂) - (ψ (z₁ + h₁) z₂ - ψ z₁ z₂)| ≤ M₂ * |h₁| * |h₂|)
    (h2x_y : ∀ z₁ z₂ h₁ h₂,
      |(ψ (z₁ + h₁) (z₂ + h₂) - ψ z₁ (z₂ + h₂)) - (ψ (z₁ + h₁) z₂ - ψ z₁ z₂)| ≤ M₂ * |h₁| * |h₂|)
    (h2y_x : ∀ z₁ z₂ h₁ h₂,
      |(ψ (z₁ + h₁) (z₂ + h₂) - ψ (z₁ + h₁) z₂) - (ψ z₁ (z₂ + h₂) - ψ z₁ z₂)| ≤ M₂ * |h₁| * |h₂|)
    (h2y_y : ∀ z₁ z₂ h₁ h₂,
      |(ψ z₁ (z₂ + h₁ + h₂) - ψ z₁ (z₂ + h₂)) - (ψ z₁ (z₂ + h₁) - ψ z₁ z₂)| ≤ M₂ * |h₁| * |h₂|) :
    let S := R * L
    let u : LatticeSite → Matrix (Fin N) (Fin N) ℂ :=
      fun x => ((ψ ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ)) : ℝ) : ℂ) • X
    let dU := discreteGradField S u
    let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ)
    let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
    let δ : ℝ := (2 * (S : ℝ))⁻¹
    let a₁ : ℝ := (S : ℝ) * (ψ (z₁ + δ) z₂ - ψ (z₁ - δ) z₂)
    let a₂ : ℝ := (S : ℝ) * (ψ z₁ (z₂ + δ) - ψ z₁ (z₂ - δ))
    staggeredCellC1Norm R (fun q => dU.1 (subcellShiftSite R c q))
        (fun q => dU.2 (subcellShiftSite R c q)) ≤
      (2 * M₁ + 4 * M₂ / (L : ℝ)) * Real.sqrt (frobNormSq X) ∧
    staggeredCellC1Norm R
        (fun q => dU.1 (subcellShiftSite R c q) - ((a₁ : ℝ) : ℂ) • X)
        (fun q => dU.2 (subcellShiftSite R c q) - ((a₂ : ℝ) : ℂ) • X) ≤
      (10 * M₂ / (L : ℝ)) * Real.sqrt (frobNormSq X) := by
  intro S u dU z₁ z₂ δ a₁ a₂
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hS_pos : (0 : ℝ) < (S : ℝ) := by dsimp only [S]; push_cast; positivity
  let f₁ : LatticeSite → ℝ := fun q =>
    let p := subcellShiftSite R c q
    (S : ℝ) * (ψ (((p.1 + 1 : ℤ) : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ)) -
      ψ ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ)))
  let f₂ : LatticeSite → ℝ := fun q =>
    let p := subcellShiftSite R c q
    (S : ℝ) * (ψ ((p.1 : ℝ) / (S : ℝ)) (((p.2 + 1 : ℤ) : ℝ) / (S : ℝ)) -
      ψ ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ)))
  have hdU1_eq : (fun q => dU.1 (subcellShiftSite R c q)) = fun q => ((f₁ q : ℝ) : ℂ) • X := by
    funext q; dsimp only [dU, discreteGradField, u, f₁]
    rw [← sub_smul, smul_smul, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
  have hdU2_eq : (fun q => dU.2 (subcellShiftSite R c q)) = fun q => ((f₂ q : ℝ) : ℂ) • X := by
    funext q; dsimp only [dU, discreteGradField, u, f₂]
    rw [← sub_smul, smul_smul, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
  have hf1_bdd : ∀ q, |f₁ q| ≤ M₁ := fun q => by
    dsimp only [f₁]
    rw [abs_mul, abs_of_pos hS_pos]
    set p := subcellShiftSite R c q
    have harg : (((p.1 + 1 : ℤ) : ℝ) / (S : ℝ)) = (p.1 : ℝ) / (S : ℝ) + (S : ℝ)⁻¹ := by
      push_cast; field_simp [hS_pos.ne']
    rw [harg]
    have hb := h1x ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ)) (S : ℝ)⁻¹
    rw [abs_of_pos (inv_pos.mpr hS_pos)] at hb
    have hm := mul_le_mul_of_nonneg_left hb hS_pos.le
    have hcancel : (S : ℝ) * (M₁ * (S : ℝ)⁻¹) = M₁ := by field_simp [hS_pos.ne']
    linarith
  have hf2_bdd : ∀ q, |f₂ q| ≤ M₁ := fun q => by
    dsimp only [f₂]
    rw [abs_mul, abs_of_pos hS_pos]
    set p := subcellShiftSite R c q
    have harg : (((p.2 + 1 : ℤ) : ℝ) / (S : ℝ)) = (p.2 : ℝ) / (S : ℝ) + (S : ℝ)⁻¹ := by
      push_cast; field_simp [hS_pos.ne']
    rw [harg]
    have hb := h1y ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ)) (S : ℝ)⁻¹
    rw [abs_of_pos (inv_pos.mpr hS_pos)] at hb
    have hm := mul_le_mul_of_nonneg_left hb hS_pos.le
    have hcancel : (S : ℝ) * (M₁ * (S : ℝ)⁻¹) = M₁ := by field_simp [hS_pos.ne']
    linarith
  -- Step differences of `f₁, f₂` are `≤ M₂ / S`, so multiplied by `R` they are `≤ M₂ / L`!
  have hRS_eq : (R : ℝ) / (S : ℝ) = (L : ℝ)⁻¹ := by
    dsimp only [S]; push_cast; field_simp [hR_pos.ne', hL_pos.ne']
  have hRS_cancel : (R : ℝ) * ((S : ℝ) * (M₂ * (S : ℝ)⁻¹ * (S : ℝ)⁻¹)) = M₂ / (L : ℝ) := by
    dsimp only [S]; push_cast; field_simp [hR_pos.ne', hL_pos.ne']
  have hf1_dx : ∀ q, (R : ℝ) * |f₁ (q.1 + 1, q.2) - f₁ q| ≤ M₂ / (L : ℝ) := fun q => by
    set px : ℝ := ((subcellShiftSite R c q).1 : ℝ) / (S : ℝ)
    set py : ℝ := ((subcellShiftSite R c q).2 : ℝ) / (S : ℝ)
    have h1 : (((subcellShiftSite R c (q.1 + 1, q.2)).1 + 1 : ℤ) : ℝ) / (S : ℝ) = px + (S : ℝ)⁻¹ + (S : ℝ)⁻¹ := by
      dsimp only [px, subcellShiftSite]; push_cast; field_simp [hS_pos.ne']; ring
    have h2 : ((subcellShiftSite R c (q.1 + 1, q.2)).1 : ℝ) / (S : ℝ) = px + (S : ℝ)⁻¹ := by
      dsimp only [px, subcellShiftSite]; push_cast; field_simp [hS_pos.ne']; ring
    have h3 : (((subcellShiftSite R c q).1 + 1 : ℤ) : ℝ) / (S : ℝ) = px + (S : ℝ)⁻¹ := by
      dsimp only [px, subcellShiftSite]; push_cast; field_simp [hS_pos.ne']
    have h4 : ((subcellShiftSite R c (q.1 + 1, q.2)).2 : ℝ) / (S : ℝ) = py := rfl
    have hrew : f₁ (q.1 + 1, q.2) - f₁ q =
        (S : ℝ) * ((ψ (px + (S : ℝ)⁻¹ + (S : ℝ)⁻¹) py - ψ (px + (S : ℝ)⁻¹) py) -
          (ψ (px + (S : ℝ)⁻¹) py - ψ px py)) := by
      dsimp only [f₁]
      rw [h1, h2, h3, h4]
      have hpx : ((subcellShiftSite R c q).1 : ℝ) / (S : ℝ) = px := rfl
      have hpy : ((subcellShiftSite R c q).2 : ℝ) / (S : ℝ) = py := rfl
      rw [hpx, hpy]; ring
    rw [hrew, abs_mul, abs_of_pos hS_pos]
    have hb := h2x_x px py (S : ℝ)⁻¹ (S : ℝ)⁻¹
    rw [abs_of_pos (inv_pos.mpr hS_pos)] at hb
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hS_pos.le) hR_pos.le
    linarith
  have hf1_dy : ∀ q, (R : ℝ) * |f₁ (q.1, q.2 + 1) - f₁ q| ≤ M₂ / (L : ℝ) := fun q => by
    set px : ℝ := ((subcellShiftSite R c q).1 : ℝ) / (S : ℝ)
    set py : ℝ := ((subcellShiftSite R c q).2 : ℝ) / (S : ℝ)
    have h1 : (((subcellShiftSite R c (q.1, q.2 + 1)).1 + 1 : ℤ) : ℝ) / (S : ℝ) = px + (S : ℝ)⁻¹ := by
      dsimp only [px, subcellShiftSite]; push_cast; field_simp [hS_pos.ne']
    have h2 : ((subcellShiftSite R c (q.1, q.2 + 1)).1 : ℝ) / (S : ℝ) = px := rfl
    have h3 : ((subcellShiftSite R c (q.1, q.2 + 1)).2 : ℝ) / (S : ℝ) = py + (S : ℝ)⁻¹ := by
      dsimp only [py, subcellShiftSite]; push_cast; field_simp [hS_pos.ne']; ring
    have h4 : (((subcellShiftSite R c q).1 + 1 : ℤ) : ℝ) / (S : ℝ) = px + (S : ℝ)⁻¹ := by
      dsimp only [px, subcellShiftSite]; push_cast; field_simp [hS_pos.ne']
    have hrew : f₁ (q.1, q.2 + 1) - f₁ q =
        (S : ℝ) * ((ψ (px + (S : ℝ)⁻¹) (py + (S : ℝ)⁻¹) - ψ px (py + (S : ℝ)⁻¹)) -
          (ψ (px + (S : ℝ)⁻¹) py - ψ px py)) := by
      dsimp only [f₁]
      rw [h1, h2, h3, h4]
      have hpx : ((subcellShiftSite R c q).1 : ℝ) / (S : ℝ) = px := rfl
      have hpy : ((subcellShiftSite R c q).2 : ℝ) / (S : ℝ) = py := rfl
      rw [hpx, hpy]; ring
    rw [hrew, abs_mul, abs_of_pos hS_pos]
    have hb := h2x_y px py (S : ℝ)⁻¹ (S : ℝ)⁻¹
    rw [abs_of_pos (inv_pos.mpr hS_pos)] at hb
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hS_pos.le) hR_pos.le
    linarith
  have hf2_dx : ∀ q, (R : ℝ) * |f₂ (q.1 + 1, q.2) - f₂ q| ≤ M₂ / (L : ℝ) := fun q => by
    set px : ℝ := ((subcellShiftSite R c q).1 : ℝ) / (S : ℝ)
    set py : ℝ := ((subcellShiftSite R c q).2 : ℝ) / (S : ℝ)
    have h1 : ((subcellShiftSite R c (q.1 + 1, q.2)).1 : ℝ) / (S : ℝ) = px + (S : ℝ)⁻¹ := by
      dsimp only [px, subcellShiftSite]; push_cast; field_simp [hS_pos.ne']; ring
    have h2 : (((subcellShiftSite R c (q.1 + 1, q.2)).2 + 1 : ℤ) : ℝ) / (S : ℝ) = py + (S : ℝ)⁻¹ := by
      dsimp only [py, subcellShiftSite]; push_cast; field_simp [hS_pos.ne']
    have h3 : ((subcellShiftSite R c (q.1 + 1, q.2)).2 : ℝ) / (S : ℝ) = py := rfl
    have h4 : (((subcellShiftSite R c q).2 + 1 : ℤ) : ℝ) / (S : ℝ) = py + (S : ℝ)⁻¹ := by
      dsimp only [py, subcellShiftSite]; push_cast; field_simp [hS_pos.ne']
    have hrew : f₂ (q.1 + 1, q.2) - f₂ q =
        (S : ℝ) * ((ψ (px + (S : ℝ)⁻¹) (py + (S : ℝ)⁻¹) - ψ (px + (S : ℝ)⁻¹) py) -
          (ψ px (py + (S : ℝ)⁻¹) - ψ px py)) := by
      dsimp only [f₂]
      rw [h1, h2, h3, h4]
      have hpx : ((subcellShiftSite R c q).1 : ℝ) / (S : ℝ) = px := rfl
      have hpy : ((subcellShiftSite R c q).2 : ℝ) / (S : ℝ) = py := rfl
      rw [hpx, hpy]; ring
    rw [hrew, abs_mul, abs_of_pos hS_pos]
    have hb := h2y_x px py (S : ℝ)⁻¹ (S : ℝ)⁻¹
    rw [abs_of_pos (inv_pos.mpr hS_pos)] at hb
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hS_pos.le) hR_pos.le
    linarith
  have hf2_dy : ∀ q, (R : ℝ) * |f₂ (q.1, q.2 + 1) - f₂ q| ≤ M₂ / (L : ℝ) := fun q => by
    set px : ℝ := ((subcellShiftSite R c q).1 : ℝ) / (S : ℝ)
    set py : ℝ := ((subcellShiftSite R c q).2 : ℝ) / (S : ℝ)
    have h1 : (((subcellShiftSite R c (q.1, q.2 + 1)).2 + 1 : ℤ) : ℝ) / (S : ℝ) = py + (S : ℝ)⁻¹ + (S : ℝ)⁻¹ := by
      dsimp only [py, subcellShiftSite]; push_cast; field_simp [hS_pos.ne']; ring
    have h2 : ((subcellShiftSite R c (q.1, q.2 + 1)).2 : ℝ) / (S : ℝ) = py + (S : ℝ)⁻¹ := by
      dsimp only [py, subcellShiftSite]; push_cast; field_simp [hS_pos.ne']; ring
    have h3 : (((subcellShiftSite R c q).2 + 1 : ℤ) : ℝ) / (S : ℝ) = py + (S : ℝ)⁻¹ := by
      dsimp only [py, subcellShiftSite]; push_cast; field_simp [hS_pos.ne']
    have h4 : ((subcellShiftSite R c (q.1, q.2 + 1)).1 : ℝ) / (S : ℝ) = px := rfl
    have hrew : f₂ (q.1, q.2 + 1) - f₂ q =
        (S : ℝ) * ((ψ px (py + (S : ℝ)⁻¹ + (S : ℝ)⁻¹) - ψ px (py + (S : ℝ)⁻¹)) -
          (ψ px (py + (S : ℝ)⁻¹) - ψ px py)) := by
      dsimp only [f₂]
      rw [h1, h2, h3, h4]
      have hpx : ((subcellShiftSite R c q).1 : ℝ) / (S : ℝ) = px := rfl
      have hpy : ((subcellShiftSite R c q).2 : ℝ) / (S : ℝ) = py := rfl
      rw [hpx, hpy]; ring
    rw [hrew, abs_mul, abs_of_pos hS_pos]
    have hb := h2y_y px py (S : ℝ)⁻¹ (S : ℝ)⁻¹
    rw [abs_of_pos (inv_pos.mpr hS_pos)] at hb
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hS_pos.le) hR_pos.le
    linarith
  constructor
  · rw [hdU1_eq, hdU2_eq]
    have hmain := staggeredCellC1Norm_smul_le R f₁ f₂ X hM₁ (div_nonneg hM₂ hL_pos.le)
      (fun q _ => hf1_bdd q) (fun q _ => hf2_bdd q)
      (fun q _ => hf1_dx q) (fun q _ => hf1_dy q)
      (fun q _ => hf2_dx q) (fun q _ => hf2_dy q)
    simpa [mul_div_assoc] using hmain
  · have hosc1 : ∀ q ∈ cellHorizEdges R, |f₁ q - a₁| ≤ 3 * M₂ / (L : ℝ) := by
      intro q hq
      have hq1 : 0 ≤ q.1 ∧ q.1 ≤ (R : ℤ) := by
        unfold cellHorizEdges at hq
        rcases Finset.mem_product.mp hq with ⟨h1, _⟩
        rcases Finset.mem_Ico.mp h1 with ⟨hl, hu⟩; exact ⟨hl, hu.le⟩
      have hq2 : 0 ≤ q.2 ∧ q.2 ≤ (R : ℤ) := by
        unfold cellHorizEdges at hq
        rcases Finset.mem_product.mp hq with ⟨_, h2⟩
        rcases Finset.mem_Icc.mp h2 with ⟨hl, hu⟩; exact ⟨hl, hu⟩
      -- Compare `f₁ q` with `S * (ψ (z₁ + 1/S) z₂ - ψ z₁ z₂)` then with `a₁ = S * (ψ (z₁ + δ) z₂ - ψ (z₁ - δ) z₂)`!
      let dx : ℝ := (q.1 : ℝ) / (S : ℝ)
      let dy : ℝ := (q.2 : ℝ) / (S : ℝ)
      have hdx_le : |dx| ≤ (L : ℝ)⁻¹ := by
        rw [abs_of_nonneg (div_nonneg (by exact_mod_cast hq1.1) hS_pos.le)]
        calc (q.1 : ℝ) / (S : ℝ) ≤ (R : ℝ) / (S : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hq1.2) hS_pos.le
          _ = (L : ℝ)⁻¹ := hRS_eq
      have hdy_le : |dy| ≤ (L : ℝ)⁻¹ := by
        rw [abs_of_nonneg (div_nonneg (by exact_mod_cast hq2.1) hS_pos.le)]
        calc (q.2 : ℝ) / (S : ℝ) ≤ (R : ℝ) / (S : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hq2.2) hS_pos.le
          _ = (L : ℝ)⁻¹ := hRS_eq
      have hx_eq : ((subcellShiftSite R c q).1 : ℝ) / (S : ℝ) = z₁ + dx := by
        dsimp only [subcellShiftSite, z₁, dx, S]; push_cast; field_simp [hR_pos.ne', hL_pos.ne']; ring
      have hy_eq : ((subcellShiftSite R c q).2 : ℝ) / (S : ℝ) = z₂ + dy := by
        dsimp only [subcellShiftSite, z₂, dy, S]; push_cast; field_simp [hR_pos.ne', hL_pos.ne']; ring
      have hx1_eq : (((subcellShiftSite R c q).1 + 1 : ℤ) : ℝ) / (S : ℝ) = z₁ + (S : ℝ)⁻¹ + dx := by
        dsimp only [subcellShiftSite, z₁, dx, S]; push_cast; field_simp [hR_pos.ne', hL_pos.ne']; ring
      let g0 : ℝ := (S : ℝ) * (ψ (z₁ + (S : ℝ)⁻¹) z₂ - ψ z₁ z₂)
      let g1 : ℝ := (S : ℝ) * (ψ (z₁ + (S : ℝ)⁻¹ + dx) z₂ - ψ (z₁ + dx) z₂)
      have hstepA : |f₁ q - g1| ≤ M₂ / (L : ℝ) := by
        dsimp only [f₁, g1]
        rw [hx1_eq, hx_eq, hy_eq, ← mul_sub, abs_mul, abs_of_pos hS_pos]
        have hb := h2x_y (z₁ + dx) z₂ (S : ℝ)⁻¹ dy
        rw [show z₁ + dx + (S : ℝ)⁻¹ = z₁ + (S : ℝ)⁻¹ + dx by ring,
            abs_of_pos (inv_pos.mpr hS_pos)] at hb
        have hm := mul_le_mul_of_nonneg_left hb hS_pos.le
        have hcancel : (S : ℝ) * (M₂ * (S : ℝ)⁻¹ * |dy|) = M₂ * |dy| := by field_simp [hS_pos.ne']
        have hle := mul_le_mul_of_nonneg_left hdy_le hM₂
        rw [← div_eq_mul_inv] at hle
        linarith
      have hstepB : |g1 - g0| ≤ M₂ / (L : ℝ) := by
        dsimp only [g1, g0]
        rw [← mul_sub, abs_mul, abs_of_pos hS_pos]
        have hb := h2x_x z₁ z₂ (S : ℝ)⁻¹ dx
        rw [abs_of_pos (inv_pos.mpr hS_pos)] at hb
        have hm := mul_le_mul_of_nonneg_left hb hS_pos.le
        have hcancel : (S : ℝ) * (M₂ * (S : ℝ)⁻¹ * |dx|) = M₂ * |dx| := by field_simp [hS_pos.ne']
        have hle := mul_le_mul_of_nonneg_left hdx_le hM₂
        rw [← div_eq_mul_inv] at hle
        linarith
      have hstepC : |g0 - a₁| ≤ M₂ / (L : ℝ) := by
        dsimp only [g0, a₁]
        rw [← mul_sub, abs_mul, abs_of_pos hS_pos]
        have hb := h2x_x (z₁ - δ) z₂ (S : ℝ)⁻¹ δ
        have ha1' : z₁ - δ + (S : ℝ)⁻¹ + δ = z₁ + (S : ℝ)⁻¹ := by ring
        have ha2' : z₁ - δ + δ = z₁ := by ring
        have ha3' : z₁ - δ + (S : ℝ)⁻¹ = z₁ + δ := by dsimp only [δ]; field_simp [hS_pos.ne']; ring
        have hδp : 0 < δ := by positivity
        rw [ha1', ha2', ha3', abs_of_pos (inv_pos.mpr hS_pos), abs_of_pos hδp] at hb
        have hm := mul_le_mul_of_nonneg_left hb hS_pos.le
        have hcancel : (S : ℝ) * (M₂ * (S : ℝ)⁻¹ * δ) = M₂ / (2 * (S : ℝ)) := by
          dsimp only [δ]; field_simp [hS_pos.ne']
        have h2SL : (L : ℝ) ≤ 2 * (S : ℝ) := by
          dsimp only [S]; push_cast; nlinarith [show (1 : ℝ) ≤ (R : ℝ) by exact_mod_cast hR]
        have hdiv : M₂ / (2 * (S : ℝ)) ≤ M₂ / (L : ℝ) :=
          div_le_div_of_nonneg_left hM₂ hL_pos h2SL
        linarith
      have ht1 := abs_sub_le (f₁ q) g1 a₁
      have ht2 := abs_sub_le g1 g0 a₁
      have h3m : M₂ / (L : ℝ) + M₂ / (L : ℝ) + M₂ / (L : ℝ) = 3 * M₂ / (L : ℝ) := by ring
      linarith
    have hosc2 : ∀ q ∈ cellVertEdges R, |f₂ q - a₂| ≤ 3 * M₂ / (L : ℝ) := by
      intro q hq
      have hq1 : 0 ≤ q.1 ∧ q.1 ≤ (R : ℤ) := by
        unfold cellVertEdges at hq
        rcases Finset.mem_product.mp hq with ⟨h1, _⟩
        rcases Finset.mem_Icc.mp h1 with ⟨hl, hu⟩; exact ⟨hl, hu⟩
      have hq2 : 0 ≤ q.2 ∧ q.2 ≤ (R : ℤ) := by
        unfold cellVertEdges at hq
        rcases Finset.mem_product.mp hq with ⟨_, h2⟩
        rcases Finset.mem_Ico.mp h2 with ⟨hl, hu⟩; exact ⟨hl, hu.le⟩
      let dx : ℝ := (q.1 : ℝ) / (S : ℝ)
      let dy : ℝ := (q.2 : ℝ) / (S : ℝ)
      have hdx_le : |dx| ≤ (L : ℝ)⁻¹ := by
        rw [abs_of_nonneg (div_nonneg (by exact_mod_cast hq1.1) hS_pos.le)]
        calc (q.1 : ℝ) / (S : ℝ) ≤ (R : ℝ) / (S : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hq1.2) hS_pos.le
          _ = (L : ℝ)⁻¹ := hRS_eq
      have hdy_le : |dy| ≤ (L : ℝ)⁻¹ := by
        rw [abs_of_nonneg (div_nonneg (by exact_mod_cast hq2.1) hS_pos.le)]
        calc (q.2 : ℝ) / (S : ℝ) ≤ (R : ℝ) / (S : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hq2.2) hS_pos.le
          _ = (L : ℝ)⁻¹ := hRS_eq
      have hx_eq : ((subcellShiftSite R c q).1 : ℝ) / (S : ℝ) = z₁ + dx := by
        dsimp only [subcellShiftSite, z₁, dx, S]; push_cast; field_simp [hR_pos.ne', hL_pos.ne']; ring
      have hy_eq : ((subcellShiftSite R c q).2 : ℝ) / (S : ℝ) = z₂ + dy := by
        dsimp only [subcellShiftSite, z₂, dy, S]; push_cast; field_simp [hR_pos.ne', hL_pos.ne']; ring
      have hy1_eq : (((subcellShiftSite R c q).2 + 1 : ℤ) : ℝ) / (S : ℝ) = z₂ + (S : ℝ)⁻¹ + dy := by
        dsimp only [subcellShiftSite, z₂, dy, S]; push_cast; field_simp [hR_pos.ne', hL_pos.ne']; ring
      let g0 : ℝ := (S : ℝ) * (ψ z₁ (z₂ + (S : ℝ)⁻¹) - ψ z₁ z₂)
      let g1 : ℝ := (S : ℝ) * (ψ z₁ (z₂ + (S : ℝ)⁻¹ + dy) - ψ z₁ (z₂ + dy))
      have hstepA : |f₂ q - g1| ≤ M₂ / (L : ℝ) := by
        dsimp only [f₂, g1]
        rw [hx_eq, hy1_eq, hy_eq, ← mul_sub, abs_mul, abs_of_pos hS_pos]
        have hb := h2y_x z₁ (z₂ + dy) dx (S : ℝ)⁻¹
        rw [show z₂ + dy + (S : ℝ)⁻¹ = z₂ + (S : ℝ)⁻¹ + dy by ring,
            abs_of_pos (inv_pos.mpr hS_pos)] at hb
        have hm := mul_le_mul_of_nonneg_left hb hS_pos.le
        have hcancel : (S : ℝ) * (M₂ * |dx| * (S : ℝ)⁻¹) = M₂ * |dx| := by field_simp [hS_pos.ne']
        have hle := mul_le_mul_of_nonneg_left hdx_le hM₂
        rw [← div_eq_mul_inv] at hle
        linarith
      have hstepB : |g1 - g0| ≤ M₂ / (L : ℝ) := by
        dsimp only [g1, g0]
        rw [← mul_sub, abs_mul, abs_of_pos hS_pos]
        have hb := h2y_y z₁ z₂ (S : ℝ)⁻¹ dy
        rw [abs_of_pos (inv_pos.mpr hS_pos)] at hb
        have hm := mul_le_mul_of_nonneg_left hb hS_pos.le
        have hcancel : (S : ℝ) * (M₂ * (S : ℝ)⁻¹ * |dy|) = M₂ * |dy| := by field_simp [hS_pos.ne']
        have hle := mul_le_mul_of_nonneg_left hdy_le hM₂
        rw [← div_eq_mul_inv] at hle
        linarith
      have hstepC : |g0 - a₂| ≤ M₂ / (L : ℝ) := by
        dsimp only [g0, a₂]
        rw [← mul_sub, abs_mul, abs_of_pos hS_pos]
        have hb := h2y_y z₁ (z₂ - δ) (S : ℝ)⁻¹ δ
        have ha1' : z₂ - δ + (S : ℝ)⁻¹ + δ = z₂ + (S : ℝ)⁻¹ := by ring
        have ha2' : z₂ - δ + δ = z₂ := by ring
        have ha3' : z₂ - δ + (S : ℝ)⁻¹ = z₂ + δ := by dsimp only [δ]; field_simp [hS_pos.ne']; ring
        have hδp : 0 < δ := by positivity
        rw [ha1', ha2', ha3', abs_of_pos (inv_pos.mpr hS_pos), abs_of_pos hδp] at hb
        have hm := mul_le_mul_of_nonneg_left hb hS_pos.le
        have hcancel : (S : ℝ) * (M₂ * (S : ℝ)⁻¹ * δ) = M₂ / (2 * (S : ℝ)) := by
          dsimp only [δ]; field_simp [hS_pos.ne']
        have h2SL : (L : ℝ) ≤ 2 * (S : ℝ) := by
          dsimp only [S]; push_cast; nlinarith [show (1 : ℝ) ≤ (R : ℝ) by exact_mod_cast hR]
        have hdiv : M₂ / (2 * (S : ℝ)) ≤ M₂ / (L : ℝ) :=
          div_le_div_of_nonneg_left hM₂ hL_pos h2SL
        linarith
      have ht1 := abs_sub_le (f₂ q) g1 a₂
      have ht2 := abs_sub_le g1 g0 a₂
      have h3m : M₂ / (L : ℝ) + M₂ / (L : ℝ) + M₂ / (L : ℝ) = 3 * M₂ / (L : ℝ) := by ring
      linarith
    have hdiff1 : (fun q => dU.1 (subcellShiftSite R c q) - ((a₁ : ℝ) : ℂ) • X) =
        fun q => (((f₁ q - a₁ : ℝ) : ℂ)) • X := by
      funext q; rw [congrFun hdU1_eq q, ← sub_smul, ← Complex.ofReal_sub]
    have hdiff2 : (fun q => dU.2 (subcellShiftSite R c q) - ((a₂ : ℝ) : ℂ) • X) =
        fun q => (((f₂ q - a₂ : ℝ) : ℂ)) • X := by
      funext q; rw [congrFun hdU2_eq q, ← sub_smul, ← Complex.ofReal_sub]
    rw [hdiff1, hdiff2]
    have hmain := staggeredCellC1Norm_smul_le R (fun q => f₁ q - a₁) (fun q => f₂ q - a₂) X
      (by positivity : 0 ≤ 3 * M₂ / (L : ℝ)) (div_nonneg hM₂ hL_pos.le)
      hosc1 hosc2
      (fun q _ => by simpa [sub_sub_sub_cancel_right] using hf1_dx q)
      (fun q _ => by simpa [sub_sub_sub_cancel_right] using hf1_dy q)
      (fun q _ => by simpa [sub_sub_sub_cancel_right] using hf2_dx q)
      (fun q _ => by simpa [sub_sub_sub_cancel_right] using hf2_dy q)
    have hrhs : 2 * (3 * M₂ / (L : ℝ)) + 4 * (M₂ / (L : ℝ)) = 10 * M₂ / (L : ℝ) := by ring
    rwa [hrhs] at hmain

/-! ### 2. Exact Paired `σ ∈ Bool` Cancellation (`+sin(2θ) - sin(2θ) = 0`) for `eq:covclaim` & Terms 3–4 -/

/-- Exact paired-phase cancellation of the `2θ` double-frequency carrier in
`endpointAvgBracketField (g_σ) (d_S f_σ)` (`v1.tex:540–660`):
for ALL `χ₀, χ₁, θ, θ' ∈ ℝ`, summing over `σ : Bool` cancels ALL `2θ` terms (including
`∂χ` derivative terms!) identically, leaving ONLY `-χ₀ χ₁ sin(θ' - θ)`! -/
public lemma paired_bool_avg_diff_cancel (χ₀ χ₁ θ θ' : ℝ) :
    ∑ σ : Bool, ((χ₀ * modePhaseG σ θ + χ₁ * modePhaseG σ θ') / 2) *
        (χ₁ * modePhaseF σ θ' - χ₀ * modePhaseF σ θ) =
      -(χ₀ * χ₁ * Real.sin (θ' - θ)) := by
  rw [Fintype.sum_bool]
  simp only [modePhaseF, modePhaseG, Bool.false_eq_true, ↓reduceIte]
  rw [Real.sin_sub]
  ring

/-- Exact paired-phase cancellation in the flipped order `endpointAvgBracketField (f_σ) (d_S g_σ)`:
leaves ONLY `+χ₀ χ₁ sin(θ' - θ)`! -/
public lemma paired_bool_avg_diff_flipped_cancel (χ₀ χ₁ θ θ' : ℝ) :
    ∑ σ : Bool, ((χ₀ * modePhaseF σ θ + χ₁ * modePhaseF σ θ') / 2) *
        (χ₁ * modePhaseG σ θ' - χ₀ * modePhaseG σ θ) =
      χ₀ * χ₁ * Real.sin (θ' - θ) := by
  rw [Fintype.sum_bool]
  simp only [modePhaseF, modePhaseG, Bool.false_eq_true, ↓reduceIte]
  rw [Real.sin_sub]
  ring

/-- Exact paired-phase vanishing of the double endpoint-average product `B_{g_σ} B_{f_σ} A`:
for ALL `χ₀, χ₁, θ, θ' ∈ ℝ`, the `σ ∈ Bool` sum vanishes IDENTICALLY! -/
public lemma paired_bool_avg_avg_cancel (χ₀ χ₁ θ θ' : ℝ) :
    ∑ σ : Bool, ((χ₀ * modePhaseG σ θ + χ₁ * modePhaseG σ θ') / 2) *
        ((χ₀ * modePhaseF σ θ + χ₁ * modePhaseF σ θ') / 2) = 0 := by
  rw [Fintype.sum_bool]
  simp only [modePhaseF, modePhaseG, Bool.false_eq_true, ↓reduceIte]
  ring

/-- Exact edgewise identity for `∑ σ : Bool, endpointAvgBracketField (physModeG ... (a, σ, k)) (d_S (physModeF ... (a, σ, k)))`:
ZERO `2θ` double-frequency carrier! At every lattice edge `p`, the horizontal (resp. vertical)
component equals `-2 p⁻³ S sin(2π k_μ / S) χ(z_p) χ(z_{p + e_μ}) • [T_a, [A·k̂, T_a]]`! -/
public theorem paired_bool_endpointAvgBracket_dS_physModeF_eq
    (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {M_cut K_cut : ℝ} (S m : ℕ)
    (a : Fin M.dim) (k : {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut})
    (p : LatticeSite) :
    let idx : Bool → OrderedModeIdx M M_cut K_cut := fun σ => (a, (σ, k))
    let q_p : ℝ := norm2Pi k.1
    let col : Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      matAd (T a) (physModeGColor M T A₁ A₂ (idx false))
    let χ : LatticeSite → ℝ := fun x => cutoffChiReal m ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ))
    (∑ σ : Bool,
      (endpointAvgBracketField (physModeG M T A₁ A₂ S m (idx σ))
        (discreteGradField S (physModeF M T S m (idx σ))).1
        (discreteGradField S (physModeF M T S m (idx σ))).2).1 p) =
      ((-(2 * q_p⁻¹ ^ 3 * (S : ℝ) * Real.sin (2 * Real.pi * (k.1.1 : ℝ) / (S : ℝ)) *
          χ p * χ (p.1 + 1, p.2)) : ℝ) : ℂ) • col ∧
    (∑ σ : Bool,
      (endpointAvgBracketField (physModeG M T A₁ A₂ S m (idx σ))
        (discreteGradField S (physModeF M T S m (idx σ))).1
        (discreteGradField S (physModeF M T S m (idx σ))).2).2 p) =
      ((-(2 * q_p⁻¹ ^ 3 * (S : ℝ) * Real.sin (2 * Real.pi * (k.1.2 : ℝ) / (S : ℝ)) *
          χ p * χ (p.1, p.2 + 1)) : ℝ) : ℂ) • col := by
  intro idx q_p col χ
  have hcol_indep : ∀ σ : Bool, physModeGColor M T A₁ A₂ (idx σ) = physModeGColor M T A₁ A₂ (idx false) := by
    intro σ; rfl
  have hmatAd_smul : ∀ (α β : ℝ) (X Y : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      matAd (((α : ℝ) : ℂ) • X) (((β : ℝ) : ℂ) • Y) = (((α * β : ℝ) : ℂ)) • matAd X Y := by
    intro α β X Y
    unfold matAd
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, smul_smul, mul_comm (β : ℂ) (α : ℂ), ← smul_sub, ← Complex.ofReal_mul]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  constructor
  · let θ : ℝ := 2 * Real.pi * ((k.1.1 : ℝ) * ((p.1 : ℝ) / (S : ℝ)) + (k.1.2 : ℝ) * ((p.2 : ℝ) / (S : ℝ)))
    let θ' : ℝ := 2 * Real.pi * ((k.1.1 : ℝ) * (((p.1 + 1 : ℤ) : ℝ) / (S : ℝ)) + (k.1.2 : ℝ) * ((p.2 : ℝ) / (S : ℝ)))
    have hθ_sub : θ' - θ = 2 * Real.pi * (k.1.1 : ℝ) / (S : ℝ) := by
      dsimp only [θ, θ']; push_cast; ring
    have hterm : ∀ σ : Bool,
        (endpointAvgBracketField (physModeG M T A₁ A₂ S m (idx σ))
          (discreteGradField S (physModeF M T S m (idx σ))).1
          (discreteGradField S (physModeF M T S m (idx σ))).2).1 p =
        (((2 * q_p⁻¹ ^ 3 * (S : ℝ) *
          (((χ p * modePhaseG σ θ + χ (p.1 + 1, p.2) * modePhaseG σ θ') / 2) *
            (χ (p.1 + 1, p.2) * modePhaseF σ θ' - χ p * modePhaseF σ θ)) : ℝ) : ℂ)) • col := by
      intro σ
      unfold endpointAvgBracketField discreteGradField physModeF physModeG physModeFCont physModeGCont
      dsimp only
      rw [hcol_indep σ, ← sub_smul, smul_smul, ← add_smul, smul_smul,
          ← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          hmatAd_smul]
      congr 2
      have hrew : ((S : ℝ) * (Real.sqrt 2 * q_p⁻¹ * χ (p.1 + 1, p.2) * modePhaseF σ θ' -
          Real.sqrt 2 * q_p⁻¹ * χ p * modePhaseF σ θ)) *
        ((1 / 2 : ℝ) * (Real.sqrt 2 * (q_p ^ 2)⁻¹ * χ p * modePhaseG σ θ +
          Real.sqrt 2 * (q_p ^ 2)⁻¹ * χ (p.1 + 1, p.2) * modePhaseG σ θ')) =
        2 * q_p⁻¹ ^ 3 * (S : ℝ) *
          (((χ p * modePhaseG σ θ + χ (p.1 + 1, p.2) * modePhaseG σ θ') / 2) *
            (χ (p.1 + 1, p.2) * modePhaseF σ θ' - χ p * modePhaseF σ θ)) := by
        calc _ = (Real.sqrt 2 * Real.sqrt 2) * (q_p⁻¹ * (q_p ^ 2)⁻¹) * (S : ℝ) *
              (((χ p * modePhaseG σ θ + χ (p.1 + 1, p.2) * modePhaseG σ θ') / 2) *
                (χ (p.1 + 1, p.2) * modePhaseF σ θ' - χ p * modePhaseF σ θ)) := by ring
          _ = 2 * q_p⁻¹ ^ 3 * (S : ℝ) *
              (((χ p * modePhaseG σ θ + χ (p.1 + 1, p.2) * modePhaseG σ θ') / 2) *
                (χ (p.1 + 1, p.2) * modePhaseF σ θ' - χ p * modePhaseF σ θ)) := by
              rw [hsq2, inv_pow]; ring
      exact hrew
    simp_rw [hterm, ← Finset.sum_smul, ← Complex.ofReal_sum, ← Finset.mul_sum,
        paired_bool_avg_diff_cancel, hθ_sub]
    congr 2; ring
  · let θ : ℝ := 2 * Real.pi * ((k.1.1 : ℝ) * ((p.1 : ℝ) / (S : ℝ)) + (k.1.2 : ℝ) * ((p.2 : ℝ) / (S : ℝ)))
    let θ' : ℝ := 2 * Real.pi * ((k.1.1 : ℝ) * ((p.1 : ℝ) / (S : ℝ)) + (k.1.2 : ℝ) * (((p.2 + 1 : ℤ) : ℝ) / (S : ℝ)))
    have hθ_sub : θ' - θ = 2 * Real.pi * (k.1.2 : ℝ) / (S : ℝ) := by
      dsimp only [θ, θ']; push_cast; ring
    have hterm : ∀ σ : Bool,
        (endpointAvgBracketField (physModeG M T A₁ A₂ S m (idx σ))
          (discreteGradField S (physModeF M T S m (idx σ))).1
          (discreteGradField S (physModeF M T S m (idx σ))).2).2 p =
        (((2 * q_p⁻¹ ^ 3 * (S : ℝ) *
          (((χ p * modePhaseG σ θ + χ (p.1, p.2 + 1) * modePhaseG σ θ') / 2) *
            (χ (p.1, p.2 + 1) * modePhaseF σ θ' - χ p * modePhaseF σ θ)) : ℝ) : ℂ)) • col := by
      intro σ
      unfold endpointAvgBracketField discreteGradField physModeF physModeG physModeFCont physModeGCont
      dsimp only
      rw [hcol_indep σ, ← sub_smul, smul_smul, ← add_smul, smul_smul,
          ← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          hmatAd_smul]
      congr 2
      have hrew : ((S : ℝ) * (Real.sqrt 2 * q_p⁻¹ * χ (p.1, p.2 + 1) * modePhaseF σ θ' -
          Real.sqrt 2 * q_p⁻¹ * χ p * modePhaseF σ θ)) *
        ((1 / 2 : ℝ) * (Real.sqrt 2 * (q_p ^ 2)⁻¹ * χ p * modePhaseG σ θ +
          Real.sqrt 2 * (q_p ^ 2)⁻¹ * χ (p.1, p.2 + 1) * modePhaseG σ θ')) =
        2 * q_p⁻¹ ^ 3 * (S : ℝ) *
          (((χ p * modePhaseG σ θ + χ (p.1, p.2 + 1) * modePhaseG σ θ') / 2) *
            (χ (p.1, p.2 + 1) * modePhaseF σ θ' - χ p * modePhaseF σ θ)) := by
        calc _ = (Real.sqrt 2 * Real.sqrt 2) * (q_p⁻¹ * (q_p ^ 2)⁻¹) * (S : ℝ) *
              (((χ p * modePhaseG σ θ + χ (p.1, p.2 + 1) * modePhaseG σ θ') / 2) *
                (χ (p.1, p.2 + 1) * modePhaseF σ θ' - χ p * modePhaseF σ θ)) := by ring
          _ = 2 * q_p⁻¹ ^ 3 * (S : ℝ) *
              (((χ p * modePhaseG σ θ + χ (p.1, p.2 + 1) * modePhaseG σ θ') / 2) *
                (χ (p.1, p.2 + 1) * modePhaseF σ θ' - χ p * modePhaseF σ θ)) := by
              rw [hsq2, inv_pow]; ring
      exact hrew
    simp_rw [hterm, ← Finset.sum_smul, ← Complex.ofReal_sum, ← Finset.mul_sum,
        paired_bool_avg_diff_cancel, hθ_sub]
    congr 2; ring

/-- Exact pointwise vanishing of `∑ σ : Bool, B_{g_σ} (B_{f_σ} F)` at EVERY single edge `p` for
ANY edge field `(F₁, F₂)` (covering constant `(A₁, A₂)` in `eq:covclaim`, `d_S f_j` in `Curr3`,
`d_S g_j` in `Curr4`, and `B_{f_j} d_S g_j` in Term 5 — making the paired `σ_i`-sum of `Curr3`
and `Curr4` vanish pointwise identically, `B_3_ward = B_4_ward = 0` after integrability!)! -/
public theorem paired_bool_double_endpointAvgBracket_eq_zero
    (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {M_cut K_cut : ℝ} (S m : ℕ)
    (a : Fin M.dim) (k : {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut})
    (p : LatticeSite) :
    let idx : Bool → OrderedModeIdx M M_cut K_cut := fun σ => (a, (σ, k))
    (∑ σ : Bool,
      let F := endpointAvgBracketField (physModeF M T S m (idx σ)) F₁ F₂
      (endpointAvgBracketField (physModeG M T A₁ A₂ S m (idx σ)) F.1 F.2).1 p) = 0 ∧
    (∑ σ : Bool,
      let F := endpointAvgBracketField (physModeF M T S m (idx σ)) F₁ F₂
      (endpointAvgBracketField (physModeG M T A₁ A₂ S m (idx σ)) F.1 F.2).2 p) = 0 := by
  intro idx
  have hcol_indep : ∀ σ : Bool, physModeGColor M T A₁ A₂ (idx σ) = physModeGColor M T A₁ A₂ (idx false) :=
    fun _ => rfl
  have hmatAd_right_smul : ∀ (α : ℝ) (X Y : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      matAd X (((α : ℝ) : ℂ) • Y) = ((α : ℝ) : ℂ) • matAd X Y := by
    intro α X Y
    unfold matAd; rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
  have hmatAd_left_smul : ∀ (α : ℝ) (X Y : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      matAd (((α : ℝ) : ℂ) • X) Y = ((α : ℝ) : ℂ) • matAd X Y := by
    intro α X Y
    unfold matAd; rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
  let q_p : ℝ := norm2Pi k.1
  let χ : LatticeSite → ℝ := fun x => cutoffChiReal m ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ))
  let col1 := matAd (matAd (F₁ p) (T a)) (physModeGColor M T A₁ A₂ (idx false))
  let col2 := matAd (matAd (F₂ p) (T a)) (physModeGColor M T A₁ A₂ (idx false))
  constructor
  · let θ : ℝ := 2 * Real.pi * ((k.1.1 : ℝ) * ((p.1 : ℝ) / (S : ℝ)) + (k.1.2 : ℝ) * ((p.2 : ℝ) / (S : ℝ)))
    let θ' : ℝ := 2 * Real.pi * ((k.1.1 : ℝ) * (((p.1 + 1 : ℤ) : ℝ) / (S : ℝ)) + (k.1.2 : ℝ) * ((p.2 : ℝ) / (S : ℝ)))
    have hterm : ∀ σ : Bool,
        (let F := endpointAvgBracketField (physModeF M T S m (idx σ)) F₁ F₂
         (endpointAvgBracketField (physModeG M T A₁ A₂ S m (idx σ)) F.1 F.2).1 p) =
        (((2 * q_p⁻¹ ^ 3 *
          (((χ p * modePhaseG σ θ + χ (p.1 + 1, p.2) * modePhaseG σ θ') / 2) *
           ((χ p * modePhaseF σ θ + χ (p.1 + 1, p.2) * modePhaseF σ θ') / 2)) : ℝ) : ℂ)) • col1 := by
      intro σ
      unfold endpointAvgBracketField physModeF physModeG physModeFCont physModeGCont
      dsimp only
      rw [hcol_indep σ, ← add_smul, ← add_smul, smul_smul, smul_smul,
          ← Complex.ofReal_add, ← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          hmatAd_right_smul, hmatAd_right_smul, hmatAd_left_smul, smul_smul, ← Complex.ofReal_mul]
      congr 2
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hrew : ((1 / 2 : ℝ) * (Real.sqrt 2 * (q_p ^ 2)⁻¹ * χ p * modePhaseG σ θ +
            Real.sqrt 2 * (q_p ^ 2)⁻¹ * χ (p.1 + 1, p.2) * modePhaseG σ θ')) *
          ((1 / 2 : ℝ) * (Real.sqrt 2 * q_p⁻¹ * χ p * modePhaseF σ θ +
            Real.sqrt 2 * q_p⁻¹ * χ (p.1 + 1, p.2) * modePhaseF σ θ')) =
          2 * q_p⁻¹ ^ 3 *
            (((χ p * modePhaseG σ θ + χ (p.1 + 1, p.2) * modePhaseG σ θ') / 2) *
             ((χ p * modePhaseF σ θ + χ (p.1 + 1, p.2) * modePhaseF σ θ') / 2)) := by
        calc _ = (Real.sqrt 2 * Real.sqrt 2) * (q_p⁻¹ * (q_p ^ 2)⁻¹) *
              (((χ p * modePhaseG σ θ + χ (p.1 + 1, p.2) * modePhaseG σ θ') / 2) *
               ((χ p * modePhaseF σ θ + χ (p.1 + 1, p.2) * modePhaseF σ θ') / 2)) := by ring
          _ = _ := by rw [hsq2, inv_pow]; ring
      exact hrew
    simp_rw [hterm, ← Finset.sum_smul, ← Complex.ofReal_sum, ← Finset.mul_sum,
        paired_bool_avg_avg_cancel, mul_zero, Complex.ofReal_zero, zero_smul]
  · let θ : ℝ := 2 * Real.pi * ((k.1.1 : ℝ) * ((p.1 : ℝ) / (S : ℝ)) + (k.1.2 : ℝ) * ((p.2 : ℝ) / (S : ℝ)))
    let θ' : ℝ := 2 * Real.pi * ((k.1.1 : ℝ) * ((p.1 : ℝ) / (S : ℝ)) + (k.1.2 : ℝ) * (((p.2 + 1 : ℤ) : ℝ) / (S : ℝ)))
    have hterm : ∀ σ : Bool,
        (let F := endpointAvgBracketField (physModeF M T S m (idx σ)) F₁ F₂
         (endpointAvgBracketField (physModeG M T A₁ A₂ S m (idx σ)) F.1 F.2).2 p) =
        (((2 * q_p⁻¹ ^ 3 *
          (((χ p * modePhaseG σ θ + χ (p.1, p.2 + 1) * modePhaseG σ θ') / 2) *
           ((χ p * modePhaseF σ θ + χ (p.1, p.2 + 1) * modePhaseF σ θ') / 2)) : ℝ) : ℂ)) • col2 := by
      intro σ
      unfold endpointAvgBracketField physModeF physModeG physModeFCont physModeGCont
      dsimp only
      rw [hcol_indep σ, ← add_smul, ← add_smul, smul_smul, smul_smul,
          ← Complex.ofReal_add, ← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          hmatAd_right_smul, hmatAd_right_smul, hmatAd_left_smul, smul_smul, ← Complex.ofReal_mul]
      congr 2
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hrew : ((1 / 2 : ℝ) * (Real.sqrt 2 * (q_p ^ 2)⁻¹ * χ p * modePhaseG σ θ +
            Real.sqrt 2 * (q_p ^ 2)⁻¹ * χ (p.1, p.2 + 1) * modePhaseG σ θ')) *
          ((1 / 2 : ℝ) * (Real.sqrt 2 * q_p⁻¹ * χ p * modePhaseF σ θ +
            Real.sqrt 2 * q_p⁻¹ * χ (p.1, p.2 + 1) * modePhaseF σ θ')) =
          2 * q_p⁻¹ ^ 3 *
            (((χ p * modePhaseG σ θ + χ (p.1, p.2 + 1) * modePhaseG σ θ') / 2) *
             ((χ p * modePhaseF σ θ + χ (p.1, p.2 + 1) * modePhaseF σ θ') / 2)) := by
        calc _ = (Real.sqrt 2 * Real.sqrt 2) * (q_p⁻¹ * (q_p ^ 2)⁻¹) *
              (((χ p * modePhaseG σ θ + χ (p.1, p.2 + 1) * modePhaseG σ θ') / 2) *
               ((χ p * modePhaseF σ θ + χ (p.1, p.2 + 1) * modePhaseF σ θ') / 2)) := by ring
          _ = _ := by rw [hsq2, inv_pow]; ring
      exact hrew
    simp_rw [hterm, ← Finset.sum_smul, ← Complex.ofReal_sum, ← Finset.mul_sum,
        paired_bool_avg_avg_cancel, mul_zero, Complex.ofReal_zero, zero_smul]

/-- Direct `staggeredCellC1Norm S` bound on the paired `σ ∈ Bool` bracket field
`∑ σ, endpointAvgBracketField g_σ (d_S f_σ)`: because ALL `2θ` oscillations canceled, its
unit-square `C¹` norm is `≤ (4 + 1024 π m) / p² * ‖[T_a, [A·k̂, T_a]]‖_HS` (independent of `p`
in the derivative factor!)! -/
public theorem paired_bool_endpointAvgBracket_dS_physModeF_C1_le
    (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {M_cut K_cut : ℝ} (hM : 0 < M_cut) {S m : ℕ} (hS : 1 ≤ S)
    (a : Fin M.dim) (k : {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut}) :
    let idx : Bool → OrderedModeIdx M M_cut K_cut := fun σ => (a, (σ, k))
    let q_p : ℝ := norm2Pi k.1
    let col : Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      matAd (T a) (physModeGColor M T A₁ A₂ (idx false))
    staggeredCellC1Norm S
      (fun p => ∑ σ : Bool,
        (endpointAvgBracketField (physModeG M T A₁ A₂ S m (idx σ))
          (discreteGradField S (physModeF M T S m (idx σ))).1
          (discreteGradField S (physModeF M T S m (idx σ))).2).1 p)
      (fun p => ∑ σ : Bool,
        (endpointAvgBracketField (physModeG M T A₁ A₂ S m (idx σ))
          (discreteGradField S (physModeF M T S m (idx σ))).1
          (discreteGradField S (physModeF M T S m (idx σ))).2).2 p) ≤
      (4 + 1024 * Real.pi * (m : ℝ)) * q_p⁻¹ ^ 2 * Real.sqrt (frobNormSq col) := by
  intro idx q_p col
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hp_pos : 0 < q_p := by
    have hmem := (mem_halfAnnulusInt_ge_M hM.le k.2).1
    rw [freq2PiNorm_eq_norm2Pi] at hmem
    linarith
  let χ : LatticeSite → ℝ := fun x => cutoffChiReal m ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ))
  let c₁ : ℝ := -(2 * q_p⁻¹ ^ 3 * (S : ℝ) * Real.sin (2 * Real.pi * (k.1.1 : ℝ) / (S : ℝ)))
  let c₂ : ℝ := -(2 * q_p⁻¹ ^ 3 * (S : ℝ) * Real.sin (2 * Real.pi * (k.1.2 : ℝ) / (S : ℝ)))
  have hrew1 : (fun p => ∑ σ : Bool,
      (endpointAvgBracketField (physModeG M T A₁ A₂ S m (idx σ))
        (discreteGradField S (physModeF M T S m (idx σ))).1
        (discreteGradField S (physModeF M T S m (idx σ))).2).1 p) =
      fun p => (((c₁ * (χ p * χ (p.1 + 1, p.2)) : ℝ) : ℂ)) • col := by
    funext p
    rw [(paired_bool_endpointAvgBracket_dS_physModeF_eq M T A₁ A₂ S m a k p).1]
    congr 2; dsimp only [c₁, χ]; ring
  have hrew2 : (fun p => ∑ σ : Bool,
      (endpointAvgBracketField (physModeG M T A₁ A₂ S m (idx σ))
        (discreteGradField S (physModeF M T S m (idx σ))).1
        (discreteGradField S (physModeF M T S m (idx σ))).2).2 p) =
      fun p => (((c₂ * (χ p * χ (p.1, p.2 + 1)) : ℝ) : ℂ)) • col := by
    funext p
    rw [(paired_bool_endpointAvgBracket_dS_physModeF_eq M T A₁ A₂ S m a k p).2]
    congr 2; dsimp only [c₂, χ]; ring
  rw [hrew1, hrew2]
  have hc_le : ∀ (v : ℝ), |v| ≤ q_p →
      |-(2 * q_p⁻¹ ^ 3 * (S : ℝ) * Real.sin (v / (S : ℝ)))| ≤ 2 * q_p⁻¹ ^ 2 := by
    intro v hv
    rw [abs_neg, show 2 * q_p⁻¹ ^ 3 * (S : ℝ) * Real.sin (v / (S : ℝ)) =
        q_p⁻¹ ^ 3 * (2 * (S : ℝ) * Real.sin ((2 * v) / (2 * (S : ℝ)))) by
          have hdiv : (2 * v) / (2 * (S : ℝ)) = v / (S : ℝ) := by field_simp [hS_pos.ne']
          rw [hdiv]; ring]
    rw [abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hp_pos) 3)]
    have hs := abs_centered_sinc_le hS_pos (2 * v)
    have h2v : |2 * v| = 2 * |v| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [h2v] at hs
    calc q_p⁻¹ ^ 3 * |2 * (S : ℝ) * Real.sin (2 * v / (2 * (S : ℝ)))|
        ≤ q_p⁻¹ ^ 3 * (2 * q_p) := mul_le_mul_of_nonneg_left (hs.trans (by linarith)) (by positivity)
      _ = 2 * q_p⁻¹ ^ 2 := by
          rw [show q_p⁻¹ ^ 3 * (2 * q_p) = 2 * (q_p⁻¹ ^ 2 * (q_p⁻¹ * q_p)) by ring,
              inv_mul_cancel₀ hp_pos.ne', mul_one]
  have hc1_le : |c₁| ≤ 2 * q_p⁻¹ ^ 2 := hc_le (2 * Real.pi * (k.1.1 : ℝ)) (by
    dsimp only [q_p, norm2Pi]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |(k.1.1 : ℝ)| = Real.sqrt ((k.1.1 : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((k.1.1 : ℝ) ^ 2 + (k.1.2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (k.1.2 : ℝ)]))
  have hc2_le : |c₂| ≤ 2 * q_p⁻¹ ^ 2 := hc_le (2 * Real.pi * (k.1.2 : ℝ)) (by
    dsimp only [q_p, norm2Pi]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |(k.1.2 : ℝ)| = Real.sqrt ((k.1.2 : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((k.1.1 : ℝ) ^ 2 + (k.1.2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (k.1.1 : ℝ)]))
  have hχ_bdd : ∀ x, |χ x| ≤ 1 := fun x => by
    have hb := (cutoffChiReal_slice_deriv_bounds m ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ)) 0 0
      (by norm_num)).choose_spec.choose_spec.choose_spec.2.2.2.1 0
    simp only [zero_mul, add_zero] at hb
    rw [abs_of_nonneg hb.1]; exact hb.2
  have hχ_step : ∀ (x δ : LatticeSite), |δ.1| + |δ.2| = 1 →
      (S : ℝ) * |χ (x.1 + δ.1, x.2 + δ.2) - χ x| ≤ 64 * Real.pi * (m : ℝ) := by
    intro x δ hδ
    have hl := cutoffChiReal_lipschitz m ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ))
      (((x.1 + δ.1 : ℤ) : ℝ) / (S : ℝ)) (((x.2 + δ.2 : ℤ) : ℝ) / (S : ℝ))
    have h1 : |(((x.1 + δ.1 : ℤ) : ℝ) / (S : ℝ)) - ((x.1 : ℝ) / (S : ℝ))| = |(δ.1 : ℝ)| / (S : ℝ) := by
      push_cast; rw [← sub_div, add_sub_cancel_left, abs_div, abs_of_pos hS_pos]
    have h2 : |(((x.2 + δ.2 : ℤ) : ℝ) / (S : ℝ)) - ((x.2 : ℝ) / (S : ℝ))| = |(δ.2 : ℝ)| / (S : ℝ) := by
      push_cast; rw [← sub_div, add_sub_cancel_left, abs_div, abs_of_pos hS_pos]
    have hsum1 : |(δ.1 : ℝ)| + |(δ.2 : ℝ)| = 1 := by exact_mod_cast hδ
    rw [h1, h2, ← add_div, hsum1] at hl
    have hm := mul_le_mul_of_nonneg_left hl hS_pos.le
    have hcancel : (S : ℝ) * (64 * Real.pi * (m : ℝ) * (1 / (S : ℝ))) = 64 * Real.pi * (m : ℝ) := by
      field_simp [hS_pos.ne']
    linarith
  have hprod_step : ∀ (e δ : LatticeSite), |δ.1| + |δ.2| = 1 → ∀ p : LatticeSite,
      (S : ℝ) * |χ (p.1 + δ.1, p.2 + δ.2) * χ (p.1 + δ.1 + e.1, p.2 + δ.2 + e.2) -
        χ p * χ (p.1 + e.1, p.2 + e.2)| ≤ 128 * Real.pi * (m : ℝ) := by
    intro e δ hδ p
    have hrew : χ (p.1 + δ.1, p.2 + δ.2) * χ (p.1 + δ.1 + e.1, p.2 + δ.2 + e.2) -
        χ p * χ (p.1 + e.1, p.2 + e.2) =
        (χ (p.1 + δ.1, p.2 + δ.2) - χ p) * χ (p.1 + δ.1 + e.1, p.2 + δ.2 + e.2) +
        χ p * (χ ((p.1 + e.1) + δ.1, (p.2 + e.2) + δ.2) - χ (p.1 + e.1, p.2 + e.2)) := by
      have h1 : p.1 + δ.1 + e.1 = (p.1 + e.1) + δ.1 := by omega
      have h2 : p.2 + δ.2 + e.2 = (p.2 + e.2) + δ.2 := by omega
      rw [h1, h2]; ring
    rw [hrew]
    have htri := abs_add_le
      ((χ (p.1 + δ.1, p.2 + δ.2) - χ p) * χ (p.1 + δ.1 + e.1, p.2 + δ.2 + e.2))
      (χ p * (χ ((p.1 + e.1) + δ.1, (p.2 + e.2) + δ.2) - χ (p.1 + e.1, p.2 + e.2)))
    rw [abs_mul, abs_mul] at htri
    have hb1 : |χ (p.1 + δ.1, p.2 + δ.2) - χ p| * |χ (p.1 + δ.1 + e.1, p.2 + δ.2 + e.2)| ≤
        |χ (p.1 + δ.1, p.2 + δ.2) - χ p| := by
      calc _ ≤ |χ (p.1 + δ.1, p.2 + δ.2) - χ p| * 1 :=
            mul_le_mul_of_nonneg_left (hχ_bdd _) (abs_nonneg _)
        _ = _ := mul_one _
    have hb2 : |χ p| * |χ ((p.1 + e.1) + δ.1, (p.2 + e.2) + δ.2) - χ (p.1 + e.1, p.2 + e.2)| ≤
        |χ ((p.1 + e.1) + δ.1, (p.2 + e.2) + δ.2) - χ (p.1 + e.1, p.2 + e.2)| := by
      calc _ ≤ 1 * |χ ((p.1 + e.1) + δ.1, (p.2 + e.2) + δ.2) - χ (p.1 + e.1, p.2 + e.2)| :=
            mul_le_mul_of_nonneg_right (hχ_bdd _) (abs_nonneg _)
        _ = _ := one_mul _
    have hm := mul_le_mul_of_nonneg_left (htri.trans (add_le_add hb1 hb2)) hS_pos.le
    rw [mul_add] at hm
    have hs1 := hχ_step p δ hδ
    have hs2 := hχ_step (p.1 + e.1, p.2 + e.2) δ hδ
    linarith
  have hmain := staggeredCellC1Norm_smul_le S
    (fun p => c₁ * (χ p * χ (p.1 + 1, p.2)))
    (fun p => c₂ * (χ p * χ (p.1, p.2 + 1))) col
    (by positivity : 0 ≤ 2 * q_p⁻¹ ^ 2)
    (by positivity : 0 ≤ 256 * Real.pi * (m : ℝ) * q_p⁻¹ ^ 2)
    (fun p _ => by
      rw [abs_mul, abs_mul]
      calc |c₁| * (|χ p| * |χ (p.1 + 1, p.2)|) ≤ (2 * q_p⁻¹ ^ 2) * (1 * 1) :=
            mul_le_mul hc1_le (mul_le_mul (hχ_bdd _) (hχ_bdd _) (abs_nonneg _) zero_le_one)
              (by positivity) (by positivity)
        _ = 2 * q_p⁻¹ ^ 2 := by ring)
    (fun p _ => by
      rw [abs_mul, abs_mul]
      calc |c₂| * (|χ p| * |χ (p.1, p.2 + 1)|) ≤ (2 * q_p⁻¹ ^ 2) * (1 * 1) :=
            mul_le_mul hc2_le (mul_le_mul (hχ_bdd _) (hχ_bdd _) (abs_nonneg _) zero_le_one)
              (by positivity) (by positivity)
        _ = 2 * q_p⁻¹ ^ 2 := by ring)
    (fun p _ => by
      rw [← mul_sub, abs_mul, ← mul_assoc, mul_comm (S : ℝ) |c₁|, mul_assoc]
      calc |c₁| * ((S : ℝ) * |χ (p.1 + 1, p.2) * χ (p.1 + 1 + 1, p.2) - χ p * χ (p.1 + 1, p.2)|)
          ≤ (2 * q_p⁻¹ ^ 2) * (128 * Real.pi * (m : ℝ)) :=
            mul_le_mul hc1_le (by simpa using hprod_step (1, 0) (1, 0) (by decide) p)
              (by positivity) (by positivity)
        _ = 256 * Real.pi * (m : ℝ) * q_p⁻¹ ^ 2 := by ring)
    (fun p _ => by
      rw [← mul_sub, abs_mul, ← mul_assoc, mul_comm (S : ℝ) |c₁|, mul_assoc]
      calc |c₁| * ((S : ℝ) * |χ (p.1, p.2 + 1) * χ (p.1 + 1, p.2 + 1) - χ p * χ (p.1 + 1, p.2)|)
          ≤ (2 * q_p⁻¹ ^ 2) * (128 * Real.pi * (m : ℝ)) :=
            mul_le_mul hc1_le (by simpa using hprod_step (1, 0) (0, 1) (by decide) p)
              (by positivity) (by positivity)
        _ = 256 * Real.pi * (m : ℝ) * q_p⁻¹ ^ 2 := by ring)
    (fun p _ => by
      rw [← mul_sub, abs_mul, ← mul_assoc, mul_comm (S : ℝ) |c₂|, mul_assoc]
      calc |c₂| * ((S : ℝ) * |χ (p.1 + 1, p.2) * χ (p.1 + 1, p.2 + 1) - χ p * χ (p.1, p.2 + 1)|)
          ≤ (2 * q_p⁻¹ ^ 2) * (128 * Real.pi * (m : ℝ)) :=
            mul_le_mul hc2_le (by simpa using hprod_step (0, 1) (1, 0) (by decide) p)
              (by positivity) (by positivity)
        _ = 256 * Real.pi * (m : ℝ) * q_p⁻¹ ^ 2 := by ring)
    (fun p _ => by
      rw [← mul_sub, abs_mul, ← mul_assoc, mul_comm (S : ℝ) |c₂|, mul_assoc]
      calc |c₂| * ((S : ℝ) * |χ (p.1, p.2 + 1) * χ (p.1, p.2 + 1 + 1) - χ p * χ (p.1, p.2 + 1)|)
          ≤ (2 * q_p⁻¹ ^ 2) * (128 * Real.pi * (m : ℝ)) :=
            mul_le_mul hc2_le (by simpa using hprod_step (0, 1) (0, 1) (by decide) p)
              (by positivity) (by positivity)
        _ = 256 * Real.pi * (m : ℝ) * q_p⁻¹ ^ 2 := by ring)
  have hcoef : (2 * (2 * q_p⁻¹ ^ 2) + 4 * (256 * Real.pi * (m : ℝ) * q_p⁻¹ ^ 2)) =
      (4 + 1024 * Real.pi * (m : ℝ)) * q_p⁻¹ ^ 2 := by ring
  rwa [hcoef] at hmain

/-! ### 3. Band-Limited `B_lin ≤ O(P(B) / M)` via `cutoffChiReal_fourier_2d` (`v1.tex:746–750`) -/

/-- Exact finite 2D Fourier expansion of `(cutoffChiReal m z₁ z₂)²` on `cutoffBox4 m = [-4m, 4m]²`
with `ℓ¹` coefficient sum `≤ 256`! -/
public theorem cutoffChiReal_sq_fourier_2d (m : ℕ) :
    ∃ c4 : (ℤ × ℤ) → ℝ,
      (∀ z₁ z₂ : ℝ, (cutoffChiReal m z₁ z₂) ^ 2 =
        ∑ q ∈ cutoffBox4 m, c4 q * Real.cos (2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * z₂))) ∧
      (∑ q ∈ cutoffBox4 m, |c4 q|) ≤ 256 := by
  obtain ⟨c2, hc2_rep, hc2_l1⟩ := cutoffChiReal_fourier_2d m
  let c4 : ℤ × ℤ → ℝ := fun r =>
    ∑ p ∈ cutoffBox2 m, ∑ q ∈ cutoffBox2 m,
      ((if (p.1 + q.1, p.2 + q.2) = r then c2 p * c2 q / 2 else 0) +
       (if (p.1 - q.1, p.2 - q.2) = r then c2 p * c2 q / 2 else 0))
  refine ⟨c4, ?_, ?_⟩
  · intro z₁ z₂
    rw [sq, hc2_rep z₁ z₂, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have htrig : ∀ p q : ℤ × ℤ,
        c2 p * Real.cos (2 * Real.pi * ((p.1 : ℝ) * z₁ + (p.2 : ℝ) * z₂)) *
          (c2 q * Real.cos (2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * z₂))) =
        (c2 p * c2 q / 2) * Real.cos (2 * Real.pi * ((((p.1 + q.1 : ℤ) : ℝ)) * z₁ + (((p.2 + q.2 : ℤ) : ℝ)) * z₂)) +
        (c2 p * c2 q / 2) * Real.cos (2 * Real.pi * ((((p.1 - q.1 : ℤ) : ℝ)) * z₁ + (((p.2 - q.2 : ℤ) : ℝ)) * z₂)) := by
      intro p q
      have h1 : 2 * Real.pi * ((((p.1 + q.1 : ℤ) : ℝ)) * z₁ + (((p.2 + q.2 : ℤ) : ℝ)) * z₂) =
          2 * Real.pi * ((p.1 : ℝ) * z₁ + (p.2 : ℝ) * z₂) +
          2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * z₂) := by push_cast; ring
      have h2 : 2 * Real.pi * ((((p.1 - q.1 : ℤ) : ℝ)) * z₁ + (((p.2 - q.2 : ℤ) : ℝ)) * z₂) =
          2 * Real.pi * ((p.1 : ℝ) * z₁ + (p.2 : ℝ) * z₂) -
          2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * z₂) := by push_cast; ring
      rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
    simp_rw [htrig]
    -- Exchange sums into `∑ r ∈ cutoffBox4 m`
    have hmem_add : ∀ p ∈ cutoffBox2 m, ∀ q ∈ cutoffBox2 m, (p.1 + q.1, p.2 + q.2) ∈ cutoffBox4 m := by
      intro p hp q hq
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
      rcases Finset.mem_Icc.mp hp1 with ⟨_, _⟩; rcases Finset.mem_Icc.mp hp2 with ⟨_, _⟩
      rcases Finset.mem_Icc.mp hq1 with ⟨_, _⟩; rcases Finset.mem_Icc.mp hq2 with ⟨_, _⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hmem_sub : ∀ p ∈ cutoffBox2 m, ∀ q ∈ cutoffBox2 m, (p.1 - q.1, p.2 - q.2) ∈ cutoffBox4 m := by
      intro p hp q hq
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
      rcases Finset.mem_Icc.mp hp1 with ⟨_, _⟩; rcases Finset.mem_Icc.mp hp2 with ⟨_, _⟩
      rcases Finset.mem_Icc.mp hq1 with ⟨_, _⟩; rcases Finset.mem_Icc.mp hq2 with ⟨_, _⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    symm
    dsimp only [c4]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q hq => ?_
    simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq (cutoffBox4 m) (p.1 + q.1, p.2 + q.2),
        Finset.sum_ite_eq (cutoffBox4 m) (p.1 - q.1, p.2 - q.2),
        ite_eq_left_iff.mpr (fun h => absurd (hmem_add p hp q hq) h),
        ite_eq_left_iff.mpr (fun h => absurd (hmem_sub p hp q hq) h)]
  · calc (∑ r ∈ cutoffBox4 m, |c4 r|)
        ≤ ∑ r ∈ cutoffBox4 m, ∑ p ∈ cutoffBox2 m, ∑ q ∈ cutoffBox2 m,
            (|if (p.1 + q.1, p.2 + q.2) = r then c2 p * c2 q / 2 else 0| +
             |if (p.1 - q.1, p.2 - q.2) = r then c2 p * c2 q / 2 else 0|) := by
          refine Finset.sum_le_sum fun r _ => ?_
          dsimp only [c4]
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => abs_add_le _ _))
      _ = ∑ p ∈ cutoffBox2 m, ∑ q ∈ cutoffBox2 m, ∑ r ∈ cutoffBox4 m,
            ((if (p.1 + q.1, p.2 + q.2) = r then |c2 p * c2 q / 2| else 0) +
             (if (p.1 - q.1, p.2 - q.2) = r then |c2 p * c2 q / 2| else 0)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by
            split_ifs <;> simp
      _ ≤ ∑ p ∈ cutoffBox2 m, ∑ q ∈ cutoffBox2 m, (|c2 p * c2 q / 2| + |c2 p * c2 q / 2|) := by
          refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
          gcongr <;> (split_ifs; exact le_rfl; exact abs_nonneg _)
      _ = (∑ p ∈ cutoffBox2 m, |c2 p|) * (∑ q ∈ cutoffBox2 m, |c2 q|) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by
            rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
      _ ≤ 16 * 16 := mul_le_mul hc2_l1 hc2_l1 (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
      _ = 256 := by norm_num

/-- Grid orthogonality helper: if `0 < L` and `|q₁| < L` and `|q₂| < L` with `(q₁, q₂) ≠ (0, 0)`,
then `∑ c : Fin L × Fin L, cos(2π q·c / L) = 0` and `∑ c, sin(2π q·c / L) = 0`. -/
private lemma sum_grid_cos_sin_eq_zero {L : ℕ} (hL : 0 < L) (q : ℤ × ℤ)
    (hq1 : |q.1| < (L : ℤ)) (hq2 : |q.2| < (L : ℤ)) (hne : q ≠ (0, 0)) :
    (∑ c : Fin L × Fin L,
      Real.cos (2 * Real.pi * ((q.1 : ℝ) * (c.1 : ℕ) + (q.2 : ℝ) * (c.2 : ℕ)) / (L : ℝ))) = 0 ∧
    (∑ c : Fin L × Fin L,
      Real.sin (2 * Real.pi * ((q.1 : ℝ) * (c.1 : ℕ) + (q.2 : ℝ) * (c.2 : ℕ)) / (L : ℝ))) = 0 := by
  have hndiv : ¬((L : ℤ) ∣ q.1 ∧ (L : ℤ) ∣ q.2) := by
    rintro ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
    have hL_pos : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL
    have hk1_0 : k1 = 0 := by
      rw [hk1, abs_mul, abs_of_pos hL_pos] at hq1
      have hlt : |k1| < 1 := by nlinarith
      rcases abs_lt.mp hlt with ⟨_, _⟩; omega
    have hk2_0 : k2 = 0 := by
      rw [hk2, abs_mul, abs_of_pos hL_pos] at hq2
      have hlt : |k2| < 1 := by nlinarith
      rcases abs_lt.mp hlt with ⟨_, _⟩; omega
    exact hne (Prod.ext (by simp [hk1, hk1_0]) (by simp [hk2, hk2_0]))
  have hexp := sum_grid_exp_two_pi_I hL q
  rw [ite_eq_right_iff.mpr (fun h => absurd h hndiv)] at hexp
  have hre := congrArg Complex.re hexp
  have him := congrArg Complex.im hexp
  simp only [Complex.re_sum, Complex.im_sum, Complex.zero_re, Complex.zero_im] at hre him
  constructor
  · convert hre using 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [show 2 * Real.pi * Complex.I * ((q.1 : ℂ) * (c.1 : ℕ) + (q.2 : ℂ) * (c.2 : ℕ)) / (L : ℂ) =
        (((2 * Real.pi * ((q.1 : ℝ) * (c.1 : ℕ) + (q.2 : ℝ) * (c.2 : ℕ)) / (L : ℝ)) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_re]
  · convert him using 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [show 2 * Real.pi * Complex.I * ((q.1 : ℂ) * (c.1 : ℕ) + (q.2 : ℂ) * (c.2 : ℕ)) / (L : ℂ) =
        (((2 * Real.pi * ((q.1 : ℝ) * (c.1 : ℕ) + (q.2 : ℝ) * (c.2 : ℕ)) / (L : ℝ)) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_im]

/-- Band condition: `k` and `l` are within `[-4m, 4m]²` in sum or difference (`k - l ∈ Q₄ ∨ k + l ∈ Q₄`). -/
def InCutoffBand (m : ℕ) (k l : ℤ × ℤ) : Prop :=
  (k.1 - l.1, k.2 - l.2) ∈ cutoffBox4 m ∨ (k.1 + l.1, k.2 + l.2) ∈ cutoffBox4 m

instance instDecidableInCutoffBand (m : ℕ) (k l : ℤ × ℤ) : Decidable (InCutoffBand m k l) := by
  unfold InCutoffBand; infer_instance

/-- Exact band-vanishing of `(gridCutoff L m)²`-weighted trig inner products on the `L × L` grid
when `¬ InCutoffBand m k l` and `K_cut / π + 4 m < L`! -/
public theorem grid_sum_chi_sq_modes_eq_zero_of_not_band
    {L m : ℕ} (hL : 0 < L) {M_cut K_cut : ℝ} (hK : 0 ≤ K_cut)
    (halias : K_cut / Real.pi + 4 * (m : ℝ) < (L : ℝ))
    {k l : ℤ × ℤ} (hk : k ∈ halfAnnulusInt M_cut K_cut) (hl : l ∈ halfAnnulusInt M_cut K_cut)
    (hfar : ¬ InCutoffBand m k l) (σ₁ σ₂ : Bool) :
    (∑ c : Fin L × Fin L,
      (gridCutoff L m c) ^ 2 * discreteRealMode L k σ₁ c * discreteRealMode L l σ₂ c) = 0 := by
  obtain ⟨c4, hc4_rep, _⟩ := cutoffChiReal_sq_fourier_2d m
  have hk_coord : ∀ x ∈ halfAnnulusInt M_cut K_cut,
      (|(x.1 : ℝ)| ≤ K_cut / (2 * Real.pi) ∧ |(x.2 : ℝ)| ≤ K_cut / (2 * Real.pi)) := by
    intro x hx
    have hnorm : freq2PiNorm x ≤ K_cut := mem_halfAnnulusInt_le_K hK hx
    rw [freq2PiNorm_eq_norm2Pi] at hnorm
    unfold norm2Pi at hnorm
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hsq : Real.sqrt ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) ≤ K_cut / (2 * Real.pi) :=
      (le_div_iff₀ h2pi).mpr (by linarith)
    constructor
    · exact ((Real.sqrt_sq_eq_abs _).symm.trans_le
        (Real.sqrt_le_sqrt (by linarith [sq_nonneg (x.2 : ℝ)]))).trans hsq
    · exact ((Real.sqrt_sq_eq_abs _).symm.trans_le
        (Real.sqrt_le_sqrt (by linarith [sq_nonneg (x.1 : ℝ)]))).trans hsq
  have hk_bd := hk_coord k hk
  have hl_bd := hk_coord l hl
  -- Express `(gridCutoff L m c)^2` via `c4`
  have hchi_eq : ∀ c : Fin L × Fin L,
      (gridCutoff L m c) ^ 2 =
        ∑ q ∈ cutoffBox4 m,
          c4 q * Real.cos (2 * Real.pi * ((q.1 : ℝ) * (c.1 : ℕ) + (q.2 : ℝ) * (c.2 : ℕ)) / (L : ℝ)) := by
    intro c
    have h1 : gridCutoff L m c = cutoffChiReal m ((c.1 : ℕ) / (L : ℝ)) ((c.2 : ℕ) / (L : ℝ)) := by
      unfold gridCutoff cutoffChiReal
      congr 2 <;> (congr 2; congr 1; ring)
    rw [h1, hc4_rep]
    refine Finset.sum_congr rfl fun q _ => by congr 2; ring
  -- For any `q ∈ cutoffBox4 m` and signs `s₁, s₂ ∈ {-1, 1}`, `|q + s₁ k + s₂ l|_∞ < L` and `≠ (0, 0)`!
  have hfreq_valid : ∀ q ∈ cutoffBox4 m, ∀ (s₁ s₂ : ℤ), (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) →
      let r : ℤ × ℤ := (q.1 + s₁ * k.1 + s₂ * l.1, q.2 + s₁ * k.2 + s₂ * l.2)
      |r.1| < (L : ℤ) ∧ |r.2| < (L : ℤ) ∧ r ≠ (0, 0) := by
    intro q hq s₁ s₂ hs₁ hs₂ r
    rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
    rcases Finset.mem_Icc.mp hq1 with ⟨hq1l, hq1u⟩
    rcases Finset.mem_Icc.mp hq2 with ⟨hq2l, hq2u⟩
    have hqa1 : |(q.1 : ℝ)| ≤ 4 * (m : ℝ) := by
      rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
    have hqa2 : |(q.2 : ℝ)| ≤ 4 * (m : ℝ) := by
      rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
    have hs1_abs : |(s₁ : ℝ)| = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
    have hs2_abs : |(s₂ : ℝ)| = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
    have hr1 : |r.1| < (L : ℤ) := by
      have hreal : |(r.1 : ℝ)| < (L : ℝ) := by
        dsimp only [r]; push_cast
        have ht1 := abs_add_le ((q.1 : ℝ) + (s₁ : ℝ) * (k.1 : ℝ)) ((s₂ : ℝ) * (l.1 : ℝ))
        have ht2 := abs_add_le (q.1 : ℝ) ((s₁ : ℝ) * (k.1 : ℝ))
        rw [abs_mul, hs1_abs, one_mul] at ht2
        rw [abs_mul, hs2_abs, one_mul] at ht1
        have hsum : K_cut / (2 * Real.pi) + K_cut / (2 * Real.pi) = K_cut / Real.pi := by ring
        linarith [hk_bd.1, hl_bd.1]
      exact_mod_cast hreal
    have hr2 : |r.2| < (L : ℤ) := by
      have hreal : |(r.2 : ℝ)| < (L : ℝ) := by
        dsimp only [r]; push_cast
        have ht1 := abs_add_le ((q.2 : ℝ) + (s₁ : ℝ) * (k.2 : ℝ)) ((s₂ : ℝ) * (l.2 : ℝ))
        have ht2 := abs_add_le (q.2 : ℝ) ((s₁ : ℝ) * (k.2 : ℝ))
        rw [abs_mul, hs1_abs, one_mul] at ht2
        rw [abs_mul, hs2_abs, one_mul] at ht1
        have hsum : K_cut / (2 * Real.pi) + K_cut / (2 * Real.pi) = K_cut / Real.pi := by ring
        linarith [hk_bd.2, hl_bd.2]
      exact_mod_cast hreal
    have hrne : r ≠ (0, 0) := by
      intro hr0
      have h1 : q.1 + s₁ * k.1 + s₂ * l.1 = 0 := congrArg Prod.fst hr0
      have h2 : q.2 + s₁ * k.2 + s₂ * l.2 = 0 := congrArg Prod.snd hr0
      apply hfar
      unfold InCutoffBand cutoffBox4
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
      · right; exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      · left; exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      · left; exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      · right; exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    exact ⟨hr1, hr2, hrne⟩
  simp_rw [hchi_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun q hq => ?_
  -- Pull out `c4 q * 2` and expand product of 3 cosines/sines into 4 sums of `cos`/`sin` at `q ± k ± l`
  let ang : ℤ × ℤ → Fin L × Fin L → ℝ := fun v c =>
    2 * Real.pi * ((v.1 : ℝ) * (c.1 : ℕ) + (v.2 : ℝ) * (c.2 : ℕ)) / (L : ℝ)
  have hpp := hfreq_valid q hq 1 1 (Or.inl rfl) (Or.inl rfl)
  have hpm := hfreq_valid q hq 1 (-1) (Or.inl rfl) (Or.inr rfl)
  have hmp := hfreq_valid q hq (-1) 1 (Or.inr rfl) (Or.inl rfl)
  have hmm := hfreq_valid q hq (-1) (-1) (Or.inr rfl) (Or.inr rfl)
  have hcos_zero : ∀ r : ℤ × ℤ, |r.1| < (L : ℤ) → |r.2| < (L : ℤ) → r ≠ (0, 0) →
      (∑ c : Fin L × Fin L, Real.cos (ang r c)) = 0 :=
    fun r h1 h2 h3 => (sum_grid_cos_sin_eq_zero hL r h1 h2 h3).1
  have hsin_zero : ∀ r : ℤ × ℤ, |r.1| < (L : ℤ) → |r.2| < (L : ℤ) → r ≠ (0, 0) →
      (∑ c : Fin L × Fin L, Real.sin (ang r c)) = 0 :=
    fun r h1 h2 h3 => (sum_grid_cos_sin_eq_zero hL r h1 h2 h3).2
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have ha_pp : ∀ c, ang (q.1 + 1 * k.1 + 1 * l.1, q.2 + 1 * k.2 + 1 * l.2) c = ang q c + ang k c + ang l c := by
    intro c; dsimp only [ang]; push_cast; ring
  have ha_pm : ∀ c, ang (q.1 + 1 * k.1 + (-1) * l.1, q.2 + 1 * k.2 + (-1) * l.2) c = ang q c + ang k c - ang l c := by
    intro c; dsimp only [ang]; push_cast; ring
  have ha_mp : ∀ c, ang (q.1 + (-1) * k.1 + 1 * l.1, q.2 + (-1) * k.2 + 1 * l.2) c = ang q c - ang k c + ang l c := by
    intro c; dsimp only [ang]; push_cast; ring
  have ha_mm : ∀ c, ang (q.1 + (-1) * k.1 + (-1) * l.1, q.2 + (-1) * k.2 + (-1) * l.2) c = ang q c - ang k c - ang l c := by
    intro c; dsimp only [ang]; push_cast; ring
  cases σ₁ <;> cases σ₂
  · -- cos * cos
    have hpt : ∀ c : Fin L × Fin L,
        c4 q * Real.cos (ang q c) * discreteRealMode L k false c * discreteRealMode L l false c =
        (c4 q / 2) * (Real.cos (ang q c + ang k c + ang l c) + Real.cos (ang q c + ang k c - ang l c) +
          Real.cos (ang q c - ang k c + ang l c) + Real.cos (ang q c - ang k c - ang l c)) := by
      intro c; unfold discreteRealMode; dsimp only [ang]
      have h1 : Real.cos (ang q c + ang k c + ang l c) + Real.cos (ang q c + ang k c - ang l c) +
          Real.cos (ang q c - ang k c + ang l c) + Real.cos (ang q c - ang k c - ang l c) =
          4 * Real.cos (ang q c) * Real.cos (ang k c) * Real.cos (ang l c) := by
        simp only [Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]; ring
      rw [h1]
      calc _ = c4 q * (Real.sqrt 2 * Real.sqrt 2) * Real.cos (ang q c) * Real.cos (ang k c) * Real.cos (ang l c) := by
            dsimp only [ang]; ring
        _ = _ := by rw [hsq2]; ring
    change (∑ c : Fin L × Fin L, c4 q * Real.cos (ang q c) * discreteRealMode L k false c * discreteRealMode L l false c) = 0
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib]
    simp_rw [← ha_pp, ← ha_pm, ← ha_mp, ← ha_mm]
    rw [hcos_zero _ hpp.1 hpp.2.1 hpp.2.2, hcos_zero _ hpm.1 hpm.2.1 hpm.2.2,
        hcos_zero _ hmp.1 hmp.2.1 hmp.2.2, hcos_zero _ hmm.1 hmm.2.1 hmm.2.2]
    ring
  · -- cos * sin
    have hpt : ∀ c : Fin L × Fin L,
        c4 q * Real.cos (ang q c) * discreteRealMode L k false c * discreteRealMode L l true c =
        (c4 q / 2) * (Real.sin (ang q c + ang k c + ang l c) - Real.sin (ang q c + ang k c - ang l c) +
          Real.sin (ang q c - ang k c + ang l c) - Real.sin (ang q c - ang k c - ang l c)) := by
      intro c; unfold discreteRealMode; dsimp only [ang]
      have h1 : Real.sin (ang q c + ang k c + ang l c) - Real.sin (ang q c + ang k c - ang l c) +
          Real.sin (ang q c - ang k c + ang l c) - Real.sin (ang q c - ang k c - ang l c) =
          4 * Real.cos (ang q c) * Real.cos (ang k c) * Real.sin (ang l c) := by
        simp only [Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]; ring
      rw [h1]
      calc _ = c4 q * (Real.sqrt 2 * Real.sqrt 2) * Real.cos (ang q c) * Real.cos (ang k c) * Real.sin (ang l c) := by
            dsimp only [ang]; ring
        _ = _ := by rw [hsq2]; ring
    change (∑ c : Fin L × Fin L, c4 q * Real.cos (ang q c) * discreteRealMode L k false c * discreteRealMode L l true c) = 0
    simp_rw [hpt, ← Finset.mul_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp_rw [← ha_pp, ← ha_pm, ← ha_mp, ← ha_mm]
    rw [hsin_zero _ hpp.1 hpp.2.1 hpp.2.2, hsin_zero _ hpm.1 hpm.2.1 hpm.2.2,
        hsin_zero _ hmp.1 hmp.2.1 hmp.2.2, hsin_zero _ hmm.1 hmm.2.1 hmm.2.2]
    ring
  · -- sin * cos
    have hpt : ∀ c : Fin L × Fin L,
        c4 q * Real.cos (ang q c) * discreteRealMode L k true c * discreteRealMode L l false c =
        (c4 q / 2) * (Real.sin (ang q c + ang k c + ang l c) + Real.sin (ang q c + ang k c - ang l c) -
          Real.sin (ang q c - ang k c + ang l c) - Real.sin (ang q c - ang k c - ang l c)) := by
      intro c; unfold discreteRealMode; dsimp only [ang]
      have h1 : Real.sin (ang q c + ang k c + ang l c) + Real.sin (ang q c + ang k c - ang l c) -
          Real.sin (ang q c - ang k c + ang l c) - Real.sin (ang q c - ang k c - ang l c) =
          4 * Real.cos (ang q c) * Real.sin (ang k c) * Real.cos (ang l c) := by
        simp only [Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]; ring
      rw [h1]
      calc _ = c4 q * (Real.sqrt 2 * Real.sqrt 2) * Real.cos (ang q c) * Real.sin (ang k c) * Real.cos (ang l c) := by
            dsimp only [ang]; ring
        _ = _ := by rw [hsq2]; ring
    change (∑ c : Fin L × Fin L, c4 q * Real.cos (ang q c) * discreteRealMode L k true c * discreteRealMode L l false c) = 0
    simp_rw [hpt, ← Finset.mul_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp_rw [← ha_pp, ← ha_pm, ← ha_mp, ← ha_mm]
    rw [hsin_zero _ hpp.1 hpp.2.1 hpp.2.2, hsin_zero _ hpm.1 hpm.2.1 hpm.2.2,
        hsin_zero _ hmp.1 hmp.2.1 hmp.2.2, hsin_zero _ hmm.1 hmm.2.1 hmm.2.2]
    ring
  · -- sin * sin
    have hpt : ∀ c : Fin L × Fin L,
        c4 q * Real.cos (ang q c) * discreteRealMode L k true c * discreteRealMode L l true c =
        (c4 q / 2) * (-Real.cos (ang q c + ang k c + ang l c) + Real.cos (ang q c + ang k c - ang l c) +
          Real.cos (ang q c - ang k c + ang l c) - Real.cos (ang q c - ang k c - ang l c)) := by
      intro c; unfold discreteRealMode; dsimp only [ang]
      have h1 : -Real.cos (ang q c + ang k c + ang l c) + Real.cos (ang q c + ang k c - ang l c) +
          Real.cos (ang q c - ang k c + ang l c) - Real.cos (ang q c - ang k c - ang l c) =
          4 * Real.cos (ang q c) * Real.sin (ang k c) * Real.sin (ang l c) := by
        simp only [Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]; ring
      rw [h1]
      calc _ = c4 q * (Real.sqrt 2 * Real.sqrt 2) * Real.cos (ang q c) * Real.sin (ang k c) * Real.sin (ang l c) := by
            dsimp only [ang]; ring
        _ = _ := by rw [hsq2]; ring
    change (∑ c : Fin L × Fin L, c4 q * Real.cos (ang q c) * discreteRealMode L k true c * discreteRealMode L l true c) = 0
    simp_rw [hpt, ← Finset.mul_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    simp_rw [← ha_pp, ← ha_pm, ← ha_mp, ← ha_mm]
    rw [hcos_zero _ hpp.1 hpp.2.1 hpp.2.2, hcos_zero _ hpm.1 hpm.2.1 hpm.2.2,
        hcos_zero _ hmp.1 hmp.2.1 hmp.2.2, hcos_zero _ hmm.1 hmm.2.1 hmm.2.2]
    ring

/-- ALL FOUR contact-vector inner products `U·U`, `V·V`, `V·U`, `U·V` vanish identically whenever
`¬ InCutoffBand m i.2.2.1 j.2.2.1` (`v1.tex:746–750`)! -/
public theorem modeContact_inner_eq_zero_of_not_band
    (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L m : ℕ} (hL : 0 < L) {M_cut K_cut : ℝ} (hK : 0 ≤ K_cut)
    (halias : K_cut / Real.pi + 4 * (m : ℝ) < (L : ℝ))
    (i j : OrderedModeIdx M M_cut K_cut)
    (hfar : ¬ InCutoffBand m i.2.2.1 j.2.2.1) :
    (∑ idx : CellNoiseIdx M L, modeContactU L m i idx * modeContactU L m j idx) = 0 ∧
    (∑ idx : CellNoiseIdx M L, modeContactV T A₁ A₂ L m i idx * modeContactV T A₁ A₂ L m j idx) = 0 ∧
    (∑ idx : CellNoiseIdx M L, modeContactV T A₁ A₂ L m i idx * modeContactU L m j idx) = 0 ∧
    (∑ idx : CellNoiseIdx M L, modeContactU L m i idx * modeContactV T A₁ A₂ L m j idx) = 0 := by
  have hzero : ∀ σ₁ σ₂ : Bool,
      (∑ c : Fin L × Fin L,
        (gridCutoff L m c) ^ 2 * discreteRealMode L i.2.2.1 σ₁ c * discreteRealMode L j.2.2.1 σ₂ c) = 0 :=
    fun σ₁ σ₂ => grid_sum_chi_sq_modes_eq_zero_of_not_band hL hK halias i.2.2.2 j.2.2.2 hfar σ₁ σ₂
  have hzero_opp_opp : (∑ c : Fin L × Fin L,
      (gridCutoff L m c) ^ 2 * (-discreteRealModeOpp L i.2.2.1 i.2.1 c) *
        (-discreteRealModeOpp L j.2.2.1 j.2.1 c)) = 0 := by
    cases h1 : i.2.1 <;> cases h2 : j.2.1 <;>
      simp only [discreteRealModeOpp_eq_swap, neg_neg, mul_neg, neg_mul, Finset.sum_neg_distrib,
        hzero, neg_zero]
  have hzero_reg_opp : (∑ c : Fin L × Fin L,
      (gridCutoff L m c) ^ 2 * discreteRealMode L i.2.2.1 i.2.1 c *
        (-discreteRealModeOpp L j.2.2.1 j.2.1 c)) = 0 := by
    cases h2 : j.2.1 <;>
      simp only [discreteRealModeOpp_eq_swap, neg_neg, mul_neg, Finset.sum_neg_distrib, hzero, neg_zero]
  have hzero_opp_reg : (∑ c : Fin L × Fin L,
      (gridCutoff L m c) ^ 2 * (-discreteRealModeOpp L i.2.2.1 i.2.1 c) *
        discreteRealMode L j.2.2.1 j.2.1 c) = 0 := by
    cases h1 : i.2.1
    · simp only [discreteRealModeOpp_eq_swap, mul_neg, neg_mul, Finset.sum_neg_distrib, hzero, neg_zero]
    · simp only [discreteRealModeOpp_eq_swap, neg_neg, hzero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_eq_zero fun μb _ => ?_
    unfold modeContactU
    by_cases h1 : μb.2 = i.1
    · by_cases h2 : μb.2 = j.1
      · have hfac : ∀ c : Fin L × Fin L,
            (if μb.2 = i.1 then (L : ℝ)⁻¹ * (gridCutoff L m c * -discreteRealModeOpp L i.2.2.1 i.2.1 c) *
              freqUnitDir i.2.2.1 μb.1 else 0) *
            (if μb.2 = j.1 then (L : ℝ)⁻¹ * (gridCutoff L m c * -discreteRealModeOpp L j.2.2.1 j.2.1 c) *
              freqUnitDir j.2.2.1 μb.1 else 0) =
            ((L : ℝ)⁻¹ * (L : ℝ)⁻¹ * freqUnitDir i.2.2.1 μb.1 * freqUnitDir j.2.2.1 μb.1) *
              ((gridCutoff L m c) ^ 2 * (-discreteRealModeOpp L i.2.2.1 i.2.1 c) *
                (-discreteRealModeOpp L j.2.2.1 j.2.1 c)) := fun c => by
          rw [ite_eq_left_iff.mpr fun h => absurd h1 h, ite_eq_left_iff.mpr fun h => absurd h2 h]; ring
        simp_rw [hfac, ← Finset.mul_sum, hzero_opp_opp, mul_zero]
      · exact Finset.sum_eq_zero fun c _ => by rw [ite_eq_right_iff.mpr fun h => absurd h h2, mul_zero]
    · exact Finset.sum_eq_zero fun c _ => by rw [ite_eq_right_iff.mpr fun h => absurd h h1, zero_mul]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_eq_zero fun μb _ => ?_
    unfold modeContactV
    have hfac : ∀ c : Fin L × Fin L,
        (L : ℝ)⁻¹ * (freq2PiNorm i.2.2.1)⁻¹ * (gridCutoff L m c * discreteRealMode L i.2.2.1 i.2.1 c) *
          freqUnitDir i.2.2.1 μb.1 * frobInner (T μb.2) (modeCommMat T A₁ A₂ i) *
          ((L : ℝ)⁻¹ * (freq2PiNorm j.2.2.1)⁻¹ * (gridCutoff L m c * discreteRealMode L j.2.2.1 j.2.1 c) *
            freqUnitDir j.2.2.1 μb.1 * frobInner (T μb.2) (modeCommMat T A₁ A₂ j)) =
        ((L : ℝ)⁻¹ * (L : ℝ)⁻¹ * (freq2PiNorm i.2.2.1)⁻¹ * (freq2PiNorm j.2.2.1)⁻¹ *
          freqUnitDir i.2.2.1 μb.1 * freqUnitDir j.2.2.1 μb.1 *
          frobInner (T μb.2) (modeCommMat T A₁ A₂ i) * frobInner (T μb.2) (modeCommMat T A₁ A₂ j)) *
          ((gridCutoff L m c) ^ 2 * discreteRealMode L i.2.2.1 i.2.1 c *
            discreteRealMode L j.2.2.1 j.2.1 c) := fun c => by ring
    simp_rw [hfac, ← Finset.mul_sum, hzero, mul_zero]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_eq_zero fun μb _ => ?_
    unfold modeContactV modeContactU
    by_cases h2 : μb.2 = j.1
    · have hfac : ∀ c : Fin L × Fin L,
          (L : ℝ)⁻¹ * (freq2PiNorm i.2.2.1)⁻¹ * (gridCutoff L m c * discreteRealMode L i.2.2.1 i.2.1 c) *
            freqUnitDir i.2.2.1 μb.1 * frobInner (T μb.2) (modeCommMat T A₁ A₂ i) *
            (if μb.2 = j.1 then (L : ℝ)⁻¹ * (gridCutoff L m c * -discreteRealModeOpp L j.2.2.1 j.2.1 c) *
              freqUnitDir j.2.2.1 μb.1 else 0) =
          ((L : ℝ)⁻¹ * (L : ℝ)⁻¹ * (freq2PiNorm i.2.2.1)⁻¹ * freqUnitDir i.2.2.1 μb.1 *
            freqUnitDir j.2.2.1 μb.1 * frobInner (T μb.2) (modeCommMat T A₁ A₂ i)) *
            ((gridCutoff L m c) ^ 2 * discreteRealMode L i.2.2.1 i.2.1 c *
              (-discreteRealModeOpp L j.2.2.1 j.2.1 c)) := fun c => by
        rw [ite_eq_left_iff.mpr fun h => absurd h2 h]; ring
      simp_rw [hfac, ← Finset.mul_sum, hzero_reg_opp, mul_zero]
    · exact Finset.sum_eq_zero fun c _ => by rw [ite_eq_right_iff.mpr fun h => absurd h h2, mul_zero]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_eq_zero fun μb _ => ?_
    unfold modeContactU modeContactV
    by_cases h1 : μb.2 = i.1
    · have hfac : ∀ c : Fin L × Fin L,
          (if μb.2 = i.1 then (L : ℝ)⁻¹ * (gridCutoff L m c * -discreteRealModeOpp L i.2.2.1 i.2.1 c) *
            freqUnitDir i.2.2.1 μb.1 else 0) *
            ((L : ℝ)⁻¹ * (freq2PiNorm j.2.2.1)⁻¹ * (gridCutoff L m c * discreteRealMode L j.2.2.1 j.2.1 c) *
              freqUnitDir j.2.2.1 μb.1 * frobInner (T μb.2) (modeCommMat T A₁ A₂ j)) =
          ((L : ℝ)⁻¹ * (L : ℝ)⁻¹ * (freq2PiNorm j.2.2.1)⁻¹ * freqUnitDir i.2.2.1 μb.1 *
            freqUnitDir j.2.2.1 μb.1 * frobInner (T μb.2) (modeCommMat T A₁ A₂ j)) *
            ((gridCutoff L m c) ^ 2 * (-discreteRealModeOpp L i.2.2.1 i.2.1 c) *
              discreteRealMode L j.2.2.1 j.2.1 c) := fun c => by
        rw [ite_eq_left_iff.mpr fun h => absurd h1 h]; ring
      simp_rw [hfac, ← Finset.mul_sum, hzero_opp_reg, mul_zero]
    · exact Finset.sum_eq_zero fun c _ => by rw [ite_eq_right_iff.mpr fun h => absurd h h1, zero_mul]

/-- Band-neighbor cardinality `≤ 2 * (8m + 1)²` and frequency equivalence `p / 2 ≤ q ≤ 2 p`
(`v1.tex:746–750`) whenever `32 * π * m ≤ M_cut`! -/
public theorem bandNeighbors_card_and_freq_equiv {M_cut K_cut : ℝ} {m : ℕ}
    (hMm : 32 * Real.pi * (m : ℝ) ≤ M_cut) (hM_pos : 0 < M_cut)
    (k : ℤ × ℤ) (hk : k ∈ halfAnnulusInt M_cut K_cut) :
    let bandSet := (halfAnnulusInt M_cut K_cut).filter (fun l =>
      (k.1 - l.1, k.2 - l.2) ∈ cutoffBox4 m ∨ (k.1 + l.1, k.2 + l.2) ∈ cutoffBox4 m)
    bandSet.card ≤ 2 * (8 * m + 1) ^ 2 ∧
    ∀ l ∈ bandSet,
      freq2PiNorm k / 2 ≤ freq2PiNorm l ∧ freq2PiNorm l ≤ 2 * freq2PiNorm k := by
  intro bandSet
  have hbox_card : (cutoffBox4 m).card = (8 * m + 1) ^ 2 := by
    unfold cutoffBox4
    rw [Finset.card_product, Int.card_Icc]
    have h : (4 * (m : ℤ) + 1 - -(4 * (m : ℤ))).toNat = 8 * m + 1 := by omega
    rw [h, sq]
  constructor
  · have hsub : bandSet ⊆
        (cutoffBox4 m).image (fun q => (k.1 - q.1, k.2 - q.2)) ∪
        (cutoffBox4 m).image (fun q => (q.1 - k.1, q.2 - k.2)) := by
      intro l hl
      rcases (Finset.mem_filter.mp hl).2 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨(k.1 - l.1, k.2 - l.2), h1, Prod.ext (by omega) (by omega)⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(k.1 + l.1, k.2 + l.2), h2, Prod.ext (by omega) (by omega)⟩)
    calc bandSet.card
        ≤ ((cutoffBox4 m).image (fun q => (k.1 - q.1, k.2 - q.2)) ∪
            (cutoffBox4 m).image (fun q => (q.1 - k.1, q.2 - k.2))).card := Finset.card_le_card hsub
      _ ≤ ((cutoffBox4 m).image (fun q => (k.1 - q.1, k.2 - q.2))).card +
          ((cutoffBox4 m).image (fun q => (q.1 - k.1, q.2 - k.2))).card := Finset.card_union_le _ _
      _ ≤ (cutoffBox4 m).card + (cutoffBox4 m).card := add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * (8 * m + 1) ^ 2 := by rw [hbox_card]; ring
  · intro l hl
    have hk_ge : M_cut ≤ freq2PiNorm k := (mem_halfAnnulusInt_ge_M hM_pos.le hk).1
    have hl_ge : M_cut ≤ freq2PiNorm l := (mem_halfAnnulusInt_ge_M hM_pos.le (Finset.mem_filter.mp hl).1).1
    -- Triangle inequality for `freq2PiNorm`: `|freq2PiNorm k - freq2PiNorm l| ≤ freq2PiNorm (k ± l)`
    have htri_2d : ∀ a b c d : ℝ,
        |Real.sqrt (a ^ 2 + b ^ 2) - Real.sqrt (c ^ 2 + d ^ 2)| ≤
          Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2) := by
      intro a b c d
      have hsub1 : ∀ x₁ y₁ x₂ y₂ : ℝ,
          Real.sqrt (x₁ ^ 2 + y₁ ^ 2) ≤ Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) + Real.sqrt (x₂ ^ 2 + y₂ ^ 2) := by
        intro x₁ y₁ x₂ y₂
        rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
        apply Real.sqrt_le_sqrt
        have hcs : (x₁ - x₂) * x₂ + (y₁ - y₂) * y₂ ≤
            Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) * Real.sqrt (x₂ ^ 2 + y₂ ^ 2) := by
          have hsq : ((x₁ - x₂) * x₂ + (y₁ - y₂) * y₂) ^ 2 ≤
              ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) * (x₂ ^ 2 + y₂ ^ 2) := by
            nlinarith [sq_nonneg ((x₁ - x₂) * y₂ - (y₁ - y₂) * x₂)]
          have hr : Real.sqrt (((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) * (x₂ ^ 2 + y₂ ^ 2)) =
              Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) * Real.sqrt (x₂ ^ 2 + y₂ ^ 2) :=
            Real.sqrt_mul (by positivity) _
          rw [← hr]
          exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq)
        rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        nlinarith
      rw [abs_le]; constructor
      · have h := hsub1 c d a b
        have hsym : (c - a) ^ 2 + (d - b) ^ 2 = (a - c) ^ 2 + (b - d) ^ 2 := by ring
        rw [hsym] at h; linarith
      · linarith [hsub1 a b c d]
    have hbox_norm : ∀ q ∈ cutoffBox4 m, freq2PiNorm q ≤ 16 * Real.pi * (m : ℝ) := by
      intro q hq
      rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
      rcases Finset.mem_Icc.mp hq1 with ⟨_, _⟩; rcases Finset.mem_Icc.mp hq2 with ⟨_, _⟩
      have h1 : |(q.1 : ℝ)| ≤ 4 * (m : ℝ) := by rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
      have h2 : |(q.2 : ℝ)| ≤ 4 * (m : ℝ) := by rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
      rw [freq2PiNorm_eq_norm2Pi]; unfold norm2Pi
      have hsq : (q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 ≤ (8 * (m : ℝ)) ^ 2 := by
        have hs1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        have hs2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
        rw [sq_abs] at hs1 hs2
        nlinarith [sq_nonneg (m : ℝ)]
      have hrt : Real.sqrt ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2) ≤ 8 * (m : ℝ) :=
        (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (by positivity)])
      nlinarith [Real.pi_pos]
    have hdiff_le : |freq2PiNorm k - freq2PiNorm l| ≤ M_cut / 2 := by
      rcases (Finset.mem_filter.mp hl).2 with h1 | h2
      · have hq := hbox_norm _ h1
        have ht := htri_2d (k.1 : ℝ) (k.2 : ℝ) (l.1 : ℝ) (l.2 : ℝ)
        have hmul := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * Real.pi)
        have hrew : 2 * Real.pi * |Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) -
            Real.sqrt ((l.1 : ℝ) ^ 2 + (l.2 : ℝ) ^ 2)| = |freq2PiNorm k - freq2PiNorm l| := by
          rw [freq2PiNorm_eq_norm2Pi, freq2PiNorm_eq_norm2Pi]; unfold norm2Pi
          rw [← abs_of_pos (by positivity : 0 < 2 * Real.pi), ← abs_mul, mul_sub,
              abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        have hrew2 : 2 * Real.pi * Real.sqrt (((k.1 : ℝ) - (l.1 : ℝ)) ^ 2 + ((k.2 : ℝ) - (l.2 : ℝ)) ^ 2) =
            freq2PiNorm (k.1 - l.1, k.2 - l.2) := by
          rw [freq2PiNorm_eq_norm2Pi]; unfold norm2Pi; push_cast; rfl
        rw [hrew, hrew2] at hmul
        linarith
      · have hq := hbox_norm _ h2
        have ht := htri_2d (k.1 : ℝ) (k.2 : ℝ) (-(l.1 : ℝ)) (-(l.2 : ℝ))
        have hmul := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * Real.pi)
        have hrew : 2 * Real.pi * |Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) -
            Real.sqrt ((-(l.1 : ℝ)) ^ 2 + (-(l.2 : ℝ)) ^ 2)| = |freq2PiNorm k - freq2PiNorm l| := by
          rw [freq2PiNorm_eq_norm2Pi, freq2PiNorm_eq_norm2Pi]; unfold norm2Pi
          rw [neg_sq, neg_sq, ← abs_of_pos (by positivity : 0 < 2 * Real.pi), ← abs_mul, mul_sub,
              abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        have hrew2 : 2 * Real.pi * Real.sqrt (((k.1 : ℝ) - -(l.1 : ℝ)) ^ 2 + ((k.2 : ℝ) - -(l.2 : ℝ)) ^ 2) =
            freq2PiNorm (k.1 + l.1, k.2 + l.2) := by
          rw [freq2PiNorm_eq_norm2Pi]; unfold norm2Pi; push_cast; congr 2; ring
        rw [hrew, hrew2] at hmul
        linarith
    rcases abs_le.mp hdiff_le with ⟨hlo, hhi⟩
    exact ⟨by linarith, by linarith⟩

/-- Cardinality upper bound for `halfAnnulusInt M_cut K_cut` (`≤ (2 * ⌈K_cut / (2π)⌉ + 1)²`). -/
public lemma halfAnnulusInt_card_le (M_cut K_cut : ℝ) :
    (halfAnnulusInt M_cut K_cut).card ≤ (2 * Nat.ceil (K_cut / (2 * Real.pi)) + 1) ^ 2 := by
  have hsub : halfAnnulusInt M_cut K_cut ⊆
      Finset.Icc (-(Nat.ceil (K_cut / (2 * Real.pi)) : ℤ)) (Nat.ceil (K_cut / (2 * Real.pi)) : ℤ) ×ˢ
      Finset.Icc (-(Nat.ceil (K_cut / (2 * Real.pi)) : ℤ)) (Nat.ceil (K_cut / (2 * Real.pi)) : ℤ) := by
    intro k hk
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1
  calc (halfAnnulusInt M_cut K_cut).card
      ≤ (Finset.Icc (-(Nat.ceil (K_cut / (2 * Real.pi)) : ℤ)) (Nat.ceil (K_cut / (2 * Real.pi)) : ℤ) ×ˢ
          Finset.Icc (-(Nat.ceil (K_cut / (2 * Real.pi)) : ℤ)) (Nat.ceil (K_cut / (2 * Real.pi)) : ℤ)).card :=
        Finset.card_le_card hsub
    _ = (2 * Nat.ceil (K_cut / (2 * Real.pi)) + 1) ^ 2 := by
        rw [Finset.card_product, Int.card_Icc]
        have h : ((Nat.ceil (K_cut / (2 * Real.pi)) : ℤ) + 1 -
            -(Nat.ceil (K_cut / (2 * Real.pi)) : ℤ)).toNat =
            2 * Nat.ceil (K_cut / (2 * Real.pi)) + 1 := by omega
        rw [h, sq]

/-- Direct dyadic-shell `∑_{k ∈ halfAnnulusInt M K} |2π k|⁻³ ≤ 4248 / ((2π)² M)` bound (`v1.tex:746–750`)! -/
public theorem halfAnnulus_inv_cube_sum_le {M_cut K_cut : ℝ} (hM : 2 * Real.pi ≤ M_cut) (hK : 0 ≤ K_cut) :
    ∑ k ∈ halfAnnulusInt M_cut K_cut, (freq2PiNorm k)⁻¹ ^ 3 ≤ 4248 / ((2 * Real.pi) ^ 2 * M_cut) := by
  have hM_pos : 0 < M_cut := lt_of_lt_of_le (by positivity) hM
  let R_max : ℕ := Nat.ceil (K_cut / (2 * Real.pi)) + 1
  let r₀ : ℕ := Nat.floor (M_cut / (4 * Real.pi))
  have hr_bounds : ∀ k ∈ halfAnnulusInt M_cut K_cut,
      1 ≤ max k.1.natAbs k.2.natAbs ∧
      M_cut / (4 * Real.pi) ≤ (max k.1.natAbs k.2.natAbs : ℝ) ∧
      max k.1.natAbs k.2.natAbs ≤ R_max := by
    intro k hk
    have hlo : M_cut ≤ freq2PiNorm k := (mem_halfAnnulusInt_ge_M hM_pos.le hk).1
    have hhi : freq2PiNorm k ≤ K_cut := mem_halfAnnulusInt_le_K hK hk
    let r : ℕ := max k.1.natAbs k.2.natAbs
    have h1 : |(k.1 : ℝ)| ≤ (r : ℝ) := by
      have hle : k.1.natAbs ≤ r := le_max_left _ _
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hle
    have h2 : |(k.2 : ℝ)| ≤ (r : ℝ) := by
      have hle : k.2.natAbs ≤ r := le_max_right _ _
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hle
    have hnorm_le : freq2PiNorm k ≤ 4 * Real.pi * (r : ℝ) := by
      rw [freq2PiNorm_eq_norm2Pi]; unfold norm2Pi
      have hsq : (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 ≤ (2 * (r : ℝ)) ^ 2 := by
        have hs1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        have hs2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
        rw [sq_abs] at hs1 hs2; nlinarith [sq_nonneg (r : ℝ)]
      have hrt := (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (by positivity)])
      nlinarith [Real.pi_pos]
    have hr_ge : M_cut / (4 * Real.pi) ≤ (r : ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hr_pos : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      rw [hr0, Nat.cast_zero] at hr_ge
      have : 0 < M_cut / (4 * Real.pi) := by positivity
      linarith
    have hr_le : r ≤ R_max := by
      have hnorm_ge : 2 * Real.pi * (r : ℝ) ≤ freq2PiNorm k := by
        rw [freq2PiNorm_eq_norm2Pi]; unfold norm2Pi
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total k.1.natAbs k.2.natAbs with h12 | h21
        · have hr2 : (r : ℝ) = |(k.2 : ℝ)| := by
            dsimp only [r]; rw [max_eq_right h12, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          rw [hr2, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (k.1 : ℝ)])
        · have hr1 : (r : ℝ) = |(k.1 : ℝ)| := by
            dsimp only [r]; rw [max_eq_left h21, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          rw [hr1, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (k.2 : ℝ)])
      have hr_K : (r : ℝ) ≤ K_cut / (2 * Real.pi) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      have hceil : r ≤ Nat.ceil (K_cut / (2 * Real.pi)) :=
        Nat.le_of_lt_succ (by
          have h1 : (r : ℝ) ≤ (Nat.ceil (K_cut / (2 * Real.pi)) : ℝ) := hr_K.trans (Nat.le_ceil _)
          have h2 : r ≤ Nat.ceil (K_cut / (2 * Real.pi)) := by exact_mod_cast h1
          omega)
      dsimp only [R_max]; omega
    exact ⟨hr_pos, by simpa [r] using hr_ge, hr_le⟩
  let rStart : ℕ := max 1 r₀
  have hpart : (∑ k ∈ halfAnnulusInt M_cut K_cut, (freq2PiNorm k)⁻¹ ^ 3) =
      ∑ r ∈ Finset.Icc rStart R_max,
        ∑ k ∈ (halfAnnulusInt M_cut K_cut).filter (fun k => max k.1.natAbs k.2.natAbs = r),
          (freq2PiNorm k)⁻¹ ^ 3 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun k => max k.1.natAbs k.2.natAbs)
      (t := Finset.Icc rStart R_max)]
    intro k hk
    obtain ⟨h1, hge, hle⟩ := hr_bounds k hk
    have hr0_le : r₀ ≤ max k.1.natAbs k.2.natAbs :=
      Nat.floor_le_of_le (by exact_mod_cast hge)
    exact Finset.mem_Icc.mpr ⟨max_le h1 hr0_le, hle⟩
  rw [hpart]
  -- Each shell `r ≥ 1` has card `≤ (2 r + 1)² ≤ 9 r²`? Better: perimeter has card `≤ 4 * (2 r + 1) ≤ 12 r`!
  have hshell_le : ∀ r ∈ Finset.Icc rStart R_max,
      (∑ k ∈ (halfAnnulusInt M_cut K_cut).filter (fun k => max k.1.natAbs k.2.natAbs = r),
        (freq2PiNorm k)⁻¹ ^ 3) ≤ 12 / ((2 * Real.pi) ^ 3 * (r : ℝ) ^ 2) := by
    intro r hr
    have hr1 : 1 ≤ r := le_trans (le_max_left 1 r₀) (Finset.mem_Icc.mp hr).1
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    let S_r := (halfAnnulusInt M_cut K_cut).filter (fun k => max k.1.natAbs k.2.natAbs = r)
    -- Every `k ∈ S_r` lies in one of 4 boundary strips of length `2r + 1`
    have hcard : S_r.card ≤ 12 * r := by
      let I := Finset.Icc (-(r : ℤ)) (r : ℤ)
      have hsub : S_r ⊆
          (I.image (fun y => ((r : ℤ), y))) ∪ (I.image (fun y => (-(r : ℤ), y))) ∪
          (I.image (fun x => (x, (r : ℤ)))) ∪ (I.image (fun x => (x, -(r : ℤ)))) := by
        intro k hk
        have hmax : max k.1.natAbs k.2.natAbs = r := (Finset.mem_filter.mp hk).2
        have h1 : k.1.natAbs ≤ r := hmax ▸ le_max_left _ _
        have h2 : k.2.natAbs ≤ r := hmax ▸ le_max_right _ _
        have hk1I : k.1 ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hk2I : k.2 ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rcases max_choice k.1.natAbs k.2.natAbs with hm1 | hm2
        · have heq : k.1.natAbs = r := hm1.symm.trans hmax
          rcases Int.natAbs_eq k.1 with hk1 | hk1
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨k.2, hk2I, Prod.ext (by omega) rfl⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨k.2, hk2I, Prod.ext (by omega) rfl⟩)))
        · have heq : k.2.natAbs = r := hm2.symm.trans hmax
          rcases Int.natAbs_eq k.2 with hk2 | hk2
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨k.1, hk1I, Prod.ext rfl (by omega)⟩))
          · exact Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨k.1, hk1I, Prod.ext rfl (by omega)⟩)
      have hIcard : I.card = 2 * r + 1 := by
        dsimp only [I]; rw [Int.card_Icc]; omega
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le
        (((I.image (fun y => ((r : ℤ), y))) ∪ (I.image (fun y => (-(r : ℤ), y)))) ∪
          (I.image (fun x => (x, (r : ℤ))))) (I.image (fun x => (x, -(r : ℤ))))
      have h3 := Finset.card_union_le
        ((I.image (fun y => ((r : ℤ), y))) ∪ (I.image (fun y => (-(r : ℤ), y))))
        (I.image (fun x => (x, (r : ℤ))))
      have h4 := Finset.card_union_le
        (I.image (fun y => ((r : ℤ), y))) (I.image (fun y => (-(r : ℤ), y)))
      have hi1 : (I.image (fun y => ((r : ℤ), y))).card ≤ 2 * r + 1 := hIcard ▸ Finset.card_image_le
      have hi2 : (I.image (fun y => (-(r : ℤ), y))).card ≤ 2 * r + 1 := hIcard ▸ Finset.card_image_le
      have hi3 : (I.image (fun x => (x, (r : ℤ)))).card ≤ 2 * r + 1 := hIcard ▸ Finset.card_image_le
      have hi4 : (I.image (fun x => (x, -(r : ℤ)))).card ≤ 2 * r + 1 := hIcard ▸ Finset.card_image_le
      omega
    have hterm : ∀ k ∈ S_r, (freq2PiNorm k)⁻¹ ^ 3 ≤ ((2 * Real.pi * (r : ℝ))⁻¹) ^ 3 := by
      intro k hk
      have hmax : max k.1.natAbs k.2.natAbs = r := (Finset.mem_filter.mp hk).2
      have hnorm_ge : 2 * Real.pi * (r : ℝ) ≤ freq2PiNorm k := by
        rw [freq2PiNorm_eq_norm2Pi]; unfold norm2Pi
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases max_choice k.1.natAbs k.2.natAbs with hm1 | hm2
        · have heq : (r : ℝ) = |(k.1 : ℝ)| := by
            have : k.1.natAbs = r := hm1.symm.trans hmax
            rw [← this, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          rw [heq, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (k.2 : ℝ)])
        · have heq : (r : ℝ) = |(k.2 : ℝ)| := by
            have : k.2.natAbs = r := hm2.symm.trans hmax
            rw [← this, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          rw [heq, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (k.1 : ℝ)])
      have hinv := inv_anti₀ (by positivity) hnorm_ge
      have hinv_nn : 0 ≤ (freq2PiNorm k)⁻¹ :=
        inv_nonneg.mpr (le_trans (by positivity) hnorm_ge)
      exact pow_le_pow_left₀ hinv_nn hinv 3
    calc (∑ k ∈ S_r, (freq2PiNorm k)⁻¹ ^ 3)
        ≤ ∑ _k ∈ S_r, ((2 * Real.pi * (r : ℝ))⁻¹) ^ 3 := Finset.sum_le_sum hterm
      _ = (S_r.card : ℝ) * ((2 * Real.pi * (r : ℝ))⁻¹) ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (12 * (r : ℝ)) * ((2 * Real.pi * (r : ℝ))⁻¹) ^ 3 := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 12 / ((2 * Real.pi) ^ 3 * (r : ℝ) ^ 2) := by
          have h2pi : (2 * Real.pi) ≠ 0 := by positivity
          field_simp [h2pi, hr_pos.ne']
  -- Telescope `∑_{r ∈ Icc rStart R_max} 1 / r² ≤ 2 / rStart`!
  have hsum_inv_sq : (∑ r ∈ Finset.Icc rStart R_max, ((r : ℝ) ^ 2)⁻¹) ≤ 2 / (rStart : ℝ) := by
    have hrS1 : 1 ≤ rStart := le_max_left 1 r₀
    have hrS_pos : (0 : ℝ) < (rStart : ℝ) := by exact_mod_cast hrS1
    by_cases hle : rStart ≤ R_max
    · have hterm_le : ∀ r ∈ Finset.Icc rStart R_max,
          ((r : ℝ) ^ 2)⁻¹ ≤ 2 * (((r : ℝ))⁻¹ - ((r + 1 : ℕ) : ℝ)⁻¹) := by
        intro r hr
        have hr1 : 1 ≤ r := le_trans hrS1 (Finset.mem_Icc.mp hr).1
        have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
        have hr1p : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
        have hdiff : ((r : ℝ))⁻¹ - ((r + 1 : ℕ) : ℝ)⁻¹ = 1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hrp.ne', (show (r : ℝ) + 1 ≠ 0 by positivity)]; ring
        rw [hdiff, show 2 * (1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ))) = 2 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ)) by ring,
            inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos hrp) (mul_pos hrp hr1p)]
        have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        push_cast; nlinarith
      have htel : ∀ a b : ℕ, a ≤ b →
          (∑ r ∈ Finset.Icc a b, (((r : ℝ))⁻¹ - ((r + 1 : ℕ) : ℝ)⁻¹)) =
            ((a : ℝ))⁻¹ - ((b + 1 : ℕ) : ℝ)⁻¹ := by
        intro a b hab
        induction b, hab using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
          have hIcc : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : k + 1 ∉ Finset.Icc a k := by simp only [Finset.mem_Icc]; omega
          rw [hIcc, Finset.sum_insert hnot, ih]; ring
      calc (∑ r ∈ Finset.Icc rStart R_max, ((r : ℝ) ^ 2)⁻¹)
          ≤ ∑ r ∈ Finset.Icc rStart R_max, 2 * (((r : ℝ))⁻¹ - ((r + 1 : ℕ) : ℝ)⁻¹) :=
            Finset.sum_le_sum hterm_le
        _ = 2 * (((rStart : ℝ))⁻¹ - ((R_max + 1 : ℕ) : ℝ)⁻¹) := by
            rw [← Finset.mul_sum, htel rStart R_max hle]
        _ ≤ 2 * ((rStart : ℝ))⁻¹ := by
            have : 0 ≤ ((R_max + 1 : ℕ) : ℝ)⁻¹ := by positivity
            linarith
        _ = 2 / (rStart : ℝ) := by ring
    · have hemp : Finset.Icc rStart R_max = ∅ := Finset.Icc_eq_empty hle
      rw [hemp, Finset.sum_empty]; positivity
  -- Relate `2 / rStart` to `16 π / M_cut` (`rStart ≥ max 1 ⌊M / (4π)⌋ ≥ M / (8π)`)
  have hrStart_ge : M_cut / (8 * Real.pi) ≤ (rStart : ℝ) := by
    by_cases hM8 : M_cut < 8 * Real.pi
    · have h1 : M_cut / (8 * Real.pi) < 1 := (div_lt_one (by positivity)).mpr hM8
      have h2 : (1 : ℝ) ≤ (rStart : ℝ) := by exact_mod_cast le_max_left 1 r₀
      linarith
    · push Not at hM8
      have hfl : M_cut / (4 * Real.pi) - 1 < (r₀ : ℝ) := Nat.sub_one_lt_floor _
      have hr0_le : (r₀ : ℝ) ≤ (rStart : ℝ) := by exact_mod_cast le_max_right 1 r₀
      have hhalf : M_cut / (8 * Real.pi) ≤ M_cut / (4 * Real.pi) - 1 := by
        have : 1 ≤ M_cut / (8 * Real.pi) := (one_le_div (by positivity)).mpr hM8
        have : M_cut / (4 * Real.pi) = 2 * (M_cut / (8 * Real.pi)) := by ring
        linarith
      linarith
  have hrS_pos : (0 : ℝ) < (rStart : ℝ) := by exact_mod_cast le_max_left 1 r₀
  calc (∑ r ∈ Finset.Icc rStart R_max,
        ∑ k ∈ (halfAnnulusInt M_cut K_cut).filter (fun k => max k.1.natAbs k.2.natAbs = r),
          (freq2PiNorm k)⁻¹ ^ 3)
      ≤ ∑ r ∈ Finset.Icc rStart R_max, 12 / ((2 * Real.pi) ^ 3 * (r : ℝ) ^ 2) :=
        Finset.sum_le_sum hshell_le
    _ = (12 / (2 * Real.pi) ^ 3) * ∑ r ∈ Finset.Icc rStart R_max, ((r : ℝ) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    _ ≤ (12 / (2 * Real.pi) ^ 3) * (2 / (rStart : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_inv_sq (by positivity)
    _ ≤ (12 / (2 * Real.pi) ^ 3) * (2 / (M_cut / (8 * Real.pi))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hrStart_ge
    _ = 96 / ((2 * Real.pi) ^ 2 * M_cut) := by
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp [hpi, hM_pos.ne']; ring
    _ ≤ 4248 / ((2 * Real.pi) ^ 2 * M_cut) :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- Direct band-limited `B_lin ≤ O(P(B) / M_cut) + O(P(B) (K_cut / L) T_ann)` bound (`v1.tex:746–750`,
ZERO `√T` loss and accommodating BOTH the deterministic sinc mismatch `p² / S² ≤ K_cut / L` AND
the `R = 1` edge-vs-corner `p / L ≤ K_cut / L` cell error via the unified combined allowance
`D(p) = A_curr / p + A_cell * (K_cut / L)`!):
using `modeContact_inner_eq_zero_of_not_band`, `bandNeighbors_card_and_freq_equiv`, and
`halfAnnulus_inv_cube_sum_le`, if the four residual expectations obey `D, D/q, D/p, D/(p q)`
for `Eff, Efg, Egf, Egg`, then the ENTIRE ordered `B_lin` sum is bounded by
`4 (M.dim)² * 2 (8m+1)² * (2 (8 + 8 C_V) v A_curr * (4248 / ((2π)² M_cut)) + 2 (4 + 6 C_V) v A_cell * (K_cut / L) * (annulus2PiT M_cut K_cut / 2))`! -/
public theorem B_lin_band_bound_le
    (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L m : ℕ} (hL : 0 < L) {M_cut K_cut : ℝ}
    (hM_2pi : 2 * Real.pi ≤ M_cut) (hK : 0 ≤ K_cut)
    (hMm : 32 * Real.pi * (m : ℝ) ≤ M_cut)
    (halias : K_cut / Real.pi + 4 * (m : ℝ) < (L : ℝ))
    (v C_V A_curr A_cell : ℝ) (hv : 0 ≤ v) (hCV : 0 ≤ C_V) (hA : 0 ≤ A_curr) (hAcell : 0 ≤ A_cell)
    (eEgg eEff eEfg eEgf : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ)
    (hUU : ∀ (i j : OrderedModeIdx M M_cut K_cut),
      |∑ idx : CellNoiseIdx M L, modeContactU L m i idx * modeContactU L m j idx| ≤ 2)
    (hVV : ∀ (i j : OrderedModeIdx M M_cut K_cut),
      |∑ idx : CellNoiseIdx M L, modeContactV T A₁ A₂ L m i idx * modeContactV T A₁ A₂ L m j idx| ≤
        C_V / (orderedModeFreq i * orderedModeFreq j))
    (hVU : ∀ (i j : OrderedModeIdx M M_cut K_cut),
      |∑ idx : CellNoiseIdx M L, modeContactV T A₁ A₂ L m i idx * modeContactU L m j idx| ≤
        C_V / orderedModeFreq i)
    (hUV : ∀ (i j : OrderedModeIdx M M_cut K_cut),
      |∑ idx : CellNoiseIdx M L, modeContactU L m i idx * modeContactV T A₁ A₂ L m j idx| ≤
        C_V / orderedModeFreq j)
    (hEgg : ∀ (i j : OrderedModeIdx M M_cut K_cut),
      |eEgg i j| ≤ (A_curr / orderedModeFreq i + A_cell * (K_cut / (L : ℝ))) /
        (orderedModeFreq i * orderedModeFreq j))
    (hEff : ∀ (i j : OrderedModeIdx M M_cut K_cut),
      |eEff i j| ≤ A_curr / orderedModeFreq i + A_cell * (K_cut / (L : ℝ)))
    (hEfg : ∀ (i j : OrderedModeIdx M M_cut K_cut),
      |eEfg i j| ≤ (A_curr / orderedModeFreq i + A_cell * (K_cut / (L : ℝ))) / orderedModeFreq j)
    (hEgf : ∀ (i j : OrderedModeIdx M M_cut K_cut),
      |eEgf i j| ≤ (A_curr / orderedModeFreq i + A_cell * (K_cut / (L : ℝ))) / orderedModeFreq i) :
    let w : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ := fun i j =>
      if orderedModeFreq j < orderedModeFreq i then 2
      else if orderedModeFreq i = orderedModeFreq j then 1 else 0
    (∑ i : OrderedModeIdx M M_cut K_cut, ∑ j : OrderedModeIdx M M_cut K_cut,
      w i j *
        (v * (∑ idx, modeContactU L m i idx * modeContactU L m j idx) * eEgg i j +
         v * (∑ idx, modeContactV T A₁ A₂ L m i idx * modeContactV T A₁ A₂ L m j idx) * eEff i j +
         v * (∑ idx, modeContactV T A₁ A₂ L m i idx * modeContactU L m j idx) * eEfg i j +
         v * (∑ idx, modeContactU L m i idx * modeContactV T A₁ A₂ L m j idx) * eEgf i j)) ≤
      (4 * (M.dim : ℝ) ^ 2 * (2 * ((8 * m + 1 : ℕ) : ℝ) ^ 2)) *
        ((2 * (4 + 6 * C_V) * v * A_curr) * (4248 / ((2 * Real.pi) ^ 2 * M_cut)) +
         (2 * (4 + 6 * C_V) * v * A_cell * (K_cut / (L : ℝ))) * annulus2PiT M_cut K_cut) := by
  intro w
  have hM_pos : 0 < M_cut := lt_of_lt_of_le (by positivity) hM_2pi
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  let C_A : ℝ := 2 * (4 + 6 * C_V) * v * A_curr
  let C_C : ℝ := 2 * (4 + 6 * C_V) * v * A_cell * (K_cut / (L : ℝ))
  have hCA_nn : 0 ≤ C_A := by dsimp only [C_A]; positivity
  have hCC_nn : 0 ≤ C_C := by dsimp only [C_C]; positivity
  let term : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ := fun i j =>
    w i j *
      (v * (∑ idx, modeContactU L m i idx * modeContactU L m j idx) * eEgg i j +
       v * (∑ idx, modeContactV T A₁ A₂ L m i idx * modeContactV T A₁ A₂ L m j idx) * eEff i j +
       v * (∑ idx, modeContactV T A₁ A₂ L m i idx * modeContactU L m j idx) * eEfg i j +
       v * (∑ idx, modeContactU L m i idx * modeContactV T A₁ A₂ L m j idx) * eEgf i j)
  have hterm_zero : ∀ i j, ¬ InCutoffBand m i.2.2.1 j.2.2.1 → term i j = 0 := by
    intro i j hfar
    obtain ⟨h1, h2, h3, h4⟩ := modeContact_inner_eq_zero_of_not_band M T A₁ A₂ hL hK halias i j hfar
    dsimp only [term]; rw [h1, h2, h3, h4]; ring
  have hterm_band : ∀ i j, InCutoffBand m i.2.2.1 j.2.2.1 →
      term i j ≤ C_A * (freq2PiNorm i.2.2.1)⁻¹ ^ 3 + C_C * (freq2PiNorm i.2.2.1)⁻¹ ^ 2 := by
    intro i j hband
    have hmem_band : j.2.2.1 ∈ (halfAnnulusInt M_cut K_cut).filter (fun l =>
        (i.2.2.1.1 - l.1, i.2.2.1.2 - l.2) ∈ cutoffBox4 m ∨
        (i.2.2.1.1 + l.1, i.2.2.1.2 + l.2) ∈ cutoffBox4 m) :=
      Finset.mem_filter.mpr ⟨j.2.2.2, hband⟩
    have hfreq := (bandNeighbors_card_and_freq_equiv hMm hM_pos i.2.2.1 i.2.2.2).2 j.2.2.1 hmem_band
    have hp_pos : 0 < orderedModeFreq i := lt_of_lt_of_le hM_pos (mem_halfAnnulusInt_ge_M hM_pos.le i.2.2.2).1
    have hq_pos : 0 < orderedModeFreq j := lt_of_lt_of_le hM_pos (mem_halfAnnulusInt_ge_M hM_pos.le j.2.2.2).1
    have hq_ge : orderedModeFreq i / 2 ≤ orderedModeFreq j := hfreq.1
    have hqinv : (orderedModeFreq j)⁻¹ ≤ 2 * (orderedModeFreq i)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hq_pos]
      have h1 : (orderedModeFreq i)⁻¹ * orderedModeFreq i = 1 := inv_mul_cancel₀ hp_pos.ne'
      have h2 := mul_le_mul_of_nonneg_left hq_ge (by positivity : 0 ≤ 2 * (orderedModeFreq i)⁻¹)
      linarith
    have hw_le : 0 ≤ w i j ∧ w i j ≤ 2 := by dsimp only [w]; split_ifs <;> norm_num
    let D_i : ℝ := A_curr / orderedModeFreq i + A_cell * (K_cut / (L : ℝ))
    have hD_nn : 0 ≤ D_i := by dsimp only [D_i]; positivity
    have h1 : |v * (∑ idx, modeContactU L m i idx * modeContactU L m j idx) * eEgg i j| ≤
        4 * v * D_i * (orderedModeFreq i)⁻¹ ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hv]
      calc v * |∑ idx, modeContactU L m i idx * modeContactU L m j idx| * |eEgg i j|
          ≤ v * 2 * (D_i / (orderedModeFreq i * orderedModeFreq j)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hUU i j) hv) (hEgg i j) (abs_nonneg _) (by positivity)
        _ = 2 * v * D_i * ((orderedModeFreq i)⁻¹ * (orderedModeFreq j)⁻¹) := by
            rw [div_eq_mul_inv, mul_inv]; ring
        _ ≤ 2 * v * D_i * ((orderedModeFreq i)⁻¹ * (2 * (orderedModeFreq i)⁻¹)) := by gcongr
        _ = 4 * v * D_i * (orderedModeFreq i)⁻¹ ^ 2 := by ring
    have h2 : |v * (∑ idx, modeContactV T A₁ A₂ L m i idx * modeContactV T A₁ A₂ L m j idx) * eEff i j| ≤
        2 * C_V * v * D_i * (orderedModeFreq i)⁻¹ ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hv]
      calc _ ≤ v * (C_V / (orderedModeFreq i * orderedModeFreq j)) * D_i :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hVV i j) hv) (hEff i j) (abs_nonneg _) (by positivity)
        _ = C_V * v * D_i * ((orderedModeFreq i)⁻¹ * (orderedModeFreq j)⁻¹) := by
            rw [div_eq_mul_inv, mul_inv]; ring
        _ ≤ C_V * v * D_i * ((orderedModeFreq i)⁻¹ * (2 * (orderedModeFreq i)⁻¹)) := by gcongr
        _ = 2 * C_V * v * D_i * (orderedModeFreq i)⁻¹ ^ 2 := by ring
    have h3 : |v * (∑ idx, modeContactV T A₁ A₂ L m i idx * modeContactU L m j idx) * eEfg i j| ≤
        2 * C_V * v * D_i * (orderedModeFreq i)⁻¹ ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hv]
      calc _ ≤ v * (C_V / orderedModeFreq i) * (D_i / orderedModeFreq j) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hVU i j) hv) (hEfg i j) (abs_nonneg _) (by positivity)
        _ = C_V * v * D_i * ((orderedModeFreq i)⁻¹ * (orderedModeFreq j)⁻¹) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]; ring
        _ ≤ C_V * v * D_i * ((orderedModeFreq i)⁻¹ * (2 * (orderedModeFreq i)⁻¹)) := by gcongr
        _ = 2 * C_V * v * D_i * (orderedModeFreq i)⁻¹ ^ 2 := by ring
    have h4 : |v * (∑ idx, modeContactU L m i idx * modeContactV T A₁ A₂ L m j idx) * eEgf i j| ≤
        2 * C_V * v * D_i * (orderedModeFreq i)⁻¹ ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hv]
      calc _ ≤ v * (C_V / orderedModeFreq j) * (D_i / orderedModeFreq i) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hUV i j) hv) (hEgf i j) (abs_nonneg _) (by positivity)
        _ = C_V * v * D_i * ((orderedModeFreq i)⁻¹ * (orderedModeFreq j)⁻¹) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]; ring
        _ ≤ C_V * v * D_i * ((orderedModeFreq i)⁻¹ * (2 * (orderedModeFreq i)⁻¹)) := by gcongr
        _ = 2 * C_V * v * D_i * (orderedModeFreq i)⁻¹ ^ 2 := by ring
    have hsum4 : v * (∑ idx, modeContactU L m i idx * modeContactU L m j idx) * eEgg i j +
        v * (∑ idx, modeContactV T A₁ A₂ L m i idx * modeContactV T A₁ A₂ L m j idx) * eEff i j +
        v * (∑ idx, modeContactV T A₁ A₂ L m i idx * modeContactU L m j idx) * eEfg i j +
        v * (∑ idx, modeContactU L m i idx * modeContactV T A₁ A₂ L m j idx) * eEgf i j ≤
        (4 + 6 * C_V) * v * D_i * (orderedModeFreq i)⁻¹ ^ 2 := by
      have ha1 := le_abs_self (v * (∑ idx, modeContactU L m i idx * modeContactU L m j idx) * eEgg i j)
      have ha2 := le_abs_self (v * (∑ idx, modeContactV T A₁ A₂ L m i idx * modeContactV T A₁ A₂ L m j idx) * eEff i j)
      have ha3 := le_abs_self (v * (∑ idx, modeContactV T A₁ A₂ L m i idx * modeContactU L m j idx) * eEfg i j)
      have ha4 := le_abs_self (v * (∑ idx, modeContactU L m i idx * modeContactV T A₁ A₂ L m j idx) * eEgf i j)
      linarith
    have hnn : 0 ≤ (4 + 6 * C_V) * v * D_i * (orderedModeFreq i)⁻¹ ^ 2 := by positivity
    dsimp only [term]
    calc w i j * _ ≤ w i j * ((4 + 6 * C_V) * v * D_i * (orderedModeFreq i)⁻¹ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum4 hw_le.1
      _ ≤ 2 * ((4 + 6 * C_V) * v * D_i * (orderedModeFreq i)⁻¹ ^ 2) :=
          mul_le_mul_of_nonneg_right hw_le.2 hnn
      _ = C_A * (freq2PiNorm i.2.2.1)⁻¹ ^ 3 + C_C * (freq2PiNorm i.2.2.1)⁻¹ ^ 2 := by
          dsimp only [C_A, C_C, D_i, orderedModeFreq]; rw [div_eq_mul_inv A_curr]; ring
  have hinner : ∀ i : OrderedModeIdx M M_cut K_cut,
      (∑ j : OrderedModeIdx M M_cut K_cut, term i j) ≤
        ((M.dim : ℝ) * 2 * (2 * ((8 * m + 1 : ℕ) : ℝ) ^ 2)) *
          (C_A * (freq2PiNorm i.2.2.1)⁻¹ ^ 3 + C_C * (freq2PiNorm i.2.2.1)⁻¹ ^ 2) := by
    intro i
    let bandSet := (halfAnnulusInt M_cut K_cut).filter (fun l =>
      (i.2.2.1.1 - l.1, i.2.2.1.2 - l.2) ∈ cutoffBox4 m ∨
      (i.2.2.1.1 + l.1, i.2.2.1.2 + l.2) ∈ cutoffBox4 m)
    have hcard := (bandNeighbors_card_and_freq_equiv hMm hM_pos i.2.2.1 i.2.2.2).1
    have hfp_nn : 0 ≤ C_A * (freq2PiNorm i.2.2.1)⁻¹ ^ 3 + C_C * (freq2PiNorm i.2.2.1)⁻¹ ^ 2 := by
      have hp_pos : 0 < freq2PiNorm i.2.2.1 := lt_of_lt_of_le hM_pos (mem_halfAnnulusInt_ge_M hM_pos.le i.2.2.2).1
      positivity
    rw [Fintype.sum_prod_type]
    calc (∑ a : Fin M.dim, ∑ p : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut}, term i (a, p))
        = ∑ a : Fin M.dim, ∑ σ : Bool, ∑ l : {k // k ∈ halfAnnulusInt M_cut K_cut}, term i (a, (σ, l)) :=
          Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
      _ ≤ ∑ _a : Fin M.dim, ∑ _σ : Bool,
            ((2 * ((8 * m + 1 : ℕ) : ℝ) ^ 2) *
              (C_A * (freq2PiNorm i.2.2.1)⁻¹ ^ 3 + C_C * (freq2PiNorm i.2.2.1)⁻¹ ^ 2)) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun σ _ => ?_
          have hsub_le : (∑ l : {k // k ∈ halfAnnulusInt M_cut K_cut}, term i (a, (σ, l))) ≤
              ∑ _l ∈ (Finset.univ.filter (fun l : {k // k ∈ halfAnnulusInt M_cut K_cut} =>
                InCutoffBand m i.2.2.1 l.1)),
                (C_A * (freq2PiNorm i.2.2.1)⁻¹ ^ 3 + C_C * (freq2PiNorm i.2.2.1)⁻¹ ^ 2) := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun l : {k // k ∈ halfAnnulusInt M_cut K_cut} => InCutoffBand m i.2.2.1 l.1)]
            have h0 : (∑ l ∈ Finset.univ.filter (fun l : {k // k ∈ halfAnnulusInt M_cut K_cut} =>
                ¬ InCutoffBand m i.2.2.1 l.1), term i (a, (σ, l))) = 0 :=
              Finset.sum_eq_zero fun l hl => hterm_zero i (a, (σ, l)) (Finset.mem_filter.mp hl).2
            rw [h0, add_zero]
            exact Finset.sum_le_sum fun l hl => hterm_band i (a, (σ, l)) (Finset.mem_filter.mp hl).2
          have hfilt_card : (Finset.univ.filter (fun l : {k // k ∈ halfAnnulusInt M_cut K_cut} =>
              InCutoffBand m i.2.2.1 l.1)).card ≤ 2 * (8 * m + 1) ^ 2 := by
            have heq : (Finset.univ.filter (fun l : {k // k ∈ halfAnnulusInt M_cut K_cut} =>
                InCutoffBand m i.2.2.1 l.1)).card ≤ bandSet.card := by
              refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
              · intro l hl; exact Finset.mem_filter.mpr ⟨l.2, (Finset.mem_filter.mp hl).2⟩
              · intro l₁ _ l₂ _ h; exact Subtype.ext h
            exact heq.trans hcard
          calc _ ≤ _ := hsub_le
            _ = ((Finset.univ.filter (fun l : {k // k ∈ halfAnnulusInt M_cut K_cut} =>
                  InCutoffBand m i.2.2.1 l.1)).card : ℝ) *
                (C_A * (freq2PiNorm i.2.2.1)⁻¹ ^ 3 + C_C * (freq2PiNorm i.2.2.1)⁻¹ ^ 2) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (2 * ((8 * m + 1 : ℕ) : ℝ) ^ 2) *
                (C_A * (freq2PiNorm i.2.2.1)⁻¹ ^ 3 + C_C * (freq2PiNorm i.2.2.1)⁻¹ ^ 2) := by
                have hcast : ((Finset.univ.filter (fun l : {k // k ∈ halfAnnulusInt M_cut K_cut} =>
                    InCutoffBand m i.2.2.1 l.1)).card : ℝ) ≤ 2 * ((8 * m + 1 : ℕ) : ℝ) ^ 2 := by
                  exact_mod_cast hfilt_card
                exact mul_le_mul_of_nonneg_right hcast hfp_nn
      _ = ((M.dim : ℝ) * 2 * (2 * ((8 * m + 1 : ℕ) : ℝ) ^ 2)) *
            (C_A * (freq2PiNorm i.2.2.1)⁻¹ ^ 3 + C_C * (freq2PiNorm i.2.2.1)⁻¹ ^ 2) := by
          simp [Finset.sum_const, Fintype.card_fin]; ring
  have hT_le : ∑ k ∈ halfAnnulusInt M_cut K_cut, (freq2PiNorm k)⁻¹ ^ 2 ≤ annulus2PiT M_cut K_cut := by
    unfold annulus2PiT
    have hsq_eq : ∀ k : ℤ × ℤ, (freq2PiNorm k)⁻¹ ^ 2 = (freq2PiNormSq k)⁻¹ := fun k => by
      unfold freq2PiNorm
      rw [inv_pow, Real.sq_sqrt (by unfold freq2PiNormSq freqNormSq; positivity)]
    simp_rw [hsq_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => by
      unfold freq2PiNormSq freqNormSq; positivity
  calc (∑ i : OrderedModeIdx M M_cut K_cut, ∑ j : OrderedModeIdx M M_cut K_cut, term i j)
      ≤ ∑ i : OrderedModeIdx M M_cut K_cut,
          ((M.dim : ℝ) * 2 * (2 * ((8 * m + 1 : ℕ) : ℝ) ^ 2)) *
            (C_A * (freq2PiNorm i.2.2.1)⁻¹ ^ 3 + C_C * (freq2PiNorm i.2.2.1)⁻¹ ^ 2) :=
        Finset.sum_le_sum fun i _ => hinner i
    _ = (4 * (M.dim : ℝ) ^ 2 * (2 * ((8 * m + 1 : ℕ) : ℝ) ^ 2)) *
          (C_A * (∑ k ∈ halfAnnulusInt M_cut K_cut, (freq2PiNorm k)⁻¹ ^ 3) +
           C_C * (∑ k ∈ halfAnnulusInt M_cut K_cut, (freq2PiNorm k)⁻¹ ^ 2)) := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        rw [← Finset.sum_attach (halfAnnulusInt M_cut K_cut),
            ← Finset.sum_attach (halfAnnulusInt M_cut K_cut)]
        have hsum_eq : (∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut},
            ((M.dim : ℝ) * 2 * (2 * ((8 * m + 1 : ℕ) : ℝ) ^ 2)) *
              (C_A * (freq2PiNorm k.1)⁻¹ ^ 3 + C_C * (freq2PiNorm k.1)⁻¹ ^ 2)) =
            ((M.dim : ℝ) * 2 * (2 * ((8 * m + 1 : ℕ) : ℝ) ^ 2)) *
              (C_A * (∑ k ∈ (halfAnnulusInt M_cut K_cut).attach, (freq2PiNorm k.1)⁻¹ ^ 3) +
               C_C * (∑ k ∈ (halfAnnulusInt M_cut K_cut).attach, (freq2PiNorm k.1)⁻¹ ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          rfl
        have hcard_b : (Fintype.card Bool : ℝ) = 2 := by simp
        rw [hsum_eq, hcard_b]; ring
    _ ≤ (4 * (M.dim : ℝ) ^ 2 * (2 * ((8 * m + 1 : ℕ) : ℝ) ^ 2)) *
          (C_A * (4248 / ((2 * Real.pi) ^ 2 * M_cut)) + C_C * annulus2PiT M_cut K_cut) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact add_le_add
          (mul_le_mul_of_nonneg_left (halfAnnulus_inv_cube_sum_le hM_2pi hK) hCA_nn)
          (mul_le_mul_of_nonneg_left hT_le hCC_nn)

/-- Paired-phase AM-GM band summation for `B_lin` (zero individual high-carrier premise, zero
inverse-cube sum, zero frequency comparison!): if the paired colour-frequency contribution
`F a b k l` (summed over `σ₁, σ₂ ∈ Bool` FIRST) vanishes outside the symmetric band
`InCutoffBand m k l` and satisfies `F a b k l ≤ H / (freq2PiNorm k * freq2PiNorm l)` on the band
(with `H ≥ 0`), then under the ordered weight `w k l` (`w k l + w l k = 2`),
`∑ a b, ∑ k l, w k l * F a b k l ≤ (M.dim)² * H * (2 * (8m + 1)²) * annulus2PiT M_cut K_cut / 2`! -/
public theorem B_lin_paired_amgm_bound_le
    (M : PCMGroupRep) {m : ℕ} {M_cut K_cut H : ℝ} (hM_pos : 0 < M_cut) (hH : 0 ≤ H)
    (F : Fin M.dim → Fin M.dim →
      {k // k ∈ halfAnnulusInt M_cut K_cut} → {k // k ∈ halfAnnulusInt M_cut K_cut} → ℝ)
    (hfar : ∀ a b k l, ¬ InCutoffBand m k.1 l.1 → F a b k l = 0)
    (hband : ∀ a b k l, InCutoffBand m k.1 l.1 →
      F a b k l ≤ H / (freq2PiNorm k.1 * freq2PiNorm l.1)) :
    let w : {k // k ∈ halfAnnulusInt M_cut K_cut} → {k // k ∈ halfAnnulusInt M_cut K_cut} → ℝ :=
      fun k l =>
        if freq2PiNorm l.1 < freq2PiNorm k.1 then 2
        else if freq2PiNorm k.1 = freq2PiNorm l.1 then 1 else 0
    (∑ a : Fin M.dim, ∑ b : Fin M.dim,
      ∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut},
      ∑ l : {k // k ∈ halfAnnulusInt M_cut K_cut},
        w k l * F a b k l) ≤
      (M.dim : ℝ) ^ 2 * H * (2 * ((8 * m + 1 : ℕ) : ℝ) ^ 2) * (annulus2PiT M_cut K_cut / 2) := by
  intro w
  have hw_nn : ∀ k l, 0 ≤ w k l := fun k l => by dsimp only [w]; split_ifs <;> norm_num
  have hw_sym : ∀ k l, w k l + w l k = 2 := fun k l => by
    dsimp only [w]
    rcases lt_trichotomy (freq2PiNorm l.1) (freq2PiNorm k.1) with hlt | heq | hgt
    · have h1 : ¬ freq2PiNorm k.1 < freq2PiNorm l.1 := not_lt.mpr hlt.le
      have h2 : ¬ freq2PiNorm l.1 = freq2PiNorm k.1 := hlt.ne
      simp [hlt, h1, h2]
    · simp [heq]; norm_num
    · have h1 : ¬ freq2PiNorm l.1 < freq2PiNorm k.1 := not_lt.mpr hgt.le
      have h2 : ¬ freq2PiNorm k.1 = freq2PiNorm l.1 := hgt.ne
      simp [hgt, h1, h2]
  have hband_sym : ∀ k l : ℤ × ℤ, InCutoffBand m k l ↔ InCutoffBand m l k := by
    intro k l
    unfold InCutoffBand cutoffBox4
    constructor <;> (rintro (h | h) <;>
      rcases Finset.mem_product.mp h with ⟨h1, h2⟩ <;>
      rcases Finset.mem_Icc.mp h1 with ⟨_, _⟩ <;> rcases Finset.mem_Icc.mp h2 with ⟨_, _⟩)
    · left; exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    · right; exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    · left; exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    · right; exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let bandFin : ℤ × ℤ → Finset {k // k ∈ halfAnnulusInt M_cut K_cut} := fun k =>
    Finset.univ.filter (fun l : {k // k ∈ halfAnnulusInt M_cut K_cut} => InCutoffBand m k l.1)
  have hband_card : ∀ k : ℤ × ℤ, (bandFin k).card ≤ 2 * (8 * m + 1) ^ 2 := by
    intro k
    have hbox_card : (cutoffBox4 m).card = (8 * m + 1) ^ 2 := by
      unfold cutoffBox4; rw [Finset.card_product, Int.card_Icc]
      have h : (4 * (m : ℤ) + 1 - -(4 * (m : ℤ))).toNat = 8 * m + 1 := by omega
      rw [h, sq]
    let bandImg := (cutoffBox4 m).image (fun q => (k.1 - q.1, k.2 - q.2)) ∪
      (cutoffBox4 m).image (fun q => (q.1 - k.1, q.2 - k.2))
    have hle_img : (bandFin k).card ≤ bandImg.card := by
      refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
      · intro l hl
        rcases (Finset.mem_filter.mp hl).2 with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨(k.1 - l.1.1, k.2 - l.1.2), h1, Prod.ext (by omega) (by omega)⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨(k.1 + l.1.1, k.2 + l.1.2), h2, Prod.ext (by omega) (by omega)⟩)
      · intro l₁ _ l₂ _ h; exact Subtype.ext h
    calc _ ≤ bandImg.card := hle_img
      _ ≤ ((cutoffBox4 m).image (fun q => (k.1 - q.1, k.2 - q.2))).card +
          ((cutoffBox4 m).image (fun q => (q.1 - k.1, q.2 - k.2))).card := Finset.card_union_le _ _
      _ ≤ (cutoffBox4 m).card + (cutoffBox4 m).card := add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * (8 * m + 1) ^ 2 := by rw [hbox_card]; ring
  have hhalf_T : (∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut}, (freq2PiNorm k.1)⁻¹ ^ 2) =
      annulus2PiT M_cut K_cut / 2 := by
    have hsq_eq : ∀ k : ℤ × ℤ, (freq2PiNorm k)⁻¹ ^ 2 = (freq2PiNormSq k)⁻¹ := fun k => by
      unfold freq2PiNorm
      rw [inv_pow, Real.sq_sqrt (by unfold freq2PiNormSq freqNormSq; positivity)]
    have heven : ∀ k : ℤ × ℤ, (freq2PiNormSq (-k.1, -k.2))⁻¹ = (freq2PiNormSq k)⁻¹ := fun k => by
      unfold freq2PiNormSq freqNormSq; push_cast; rw [neg_sq, neg_sq]
    have hsum := sum_annulusInt_eq_two_mul_half (M := M_cut) (K := K_cut)
      (fun k => (freq2PiNormSq k)⁻¹) heven
    have hattach : (∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut}, (freq2PiNorm k.1)⁻¹ ^ 2) =
        ∑ k ∈ halfAnnulusInt M_cut K_cut, (freq2PiNormSq k)⁻¹ := by
      simp_rw [hsq_eq]
      exact Finset.sum_attach (halfAnnulusInt M_cut K_cut) (fun k => (freq2PiNormSq k)⁻¹)
    unfold annulus2PiT
    rw [hattach, hsum]; ring
  have hcast_band : ∀ k : ℤ × ℤ, ((bandFin k).card : ℝ) ≤ 2 * ((8 * m + 1 : ℕ) : ℝ) ^ 2 := fun k => by
    have h1 : ((bandFin k).card : ℝ) ≤ ((2 * (8 * m + 1) ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr (hband_card k)
    simpa [Nat.cast_mul, Nat.cast_pow] using h1
  -- Bound each colour pair `(a, b)` via symmetric majorant + `w k l + w l k = 2` + AM-GM `2/(pq) ≤ 1/p² + 1/q²`
  have hab_le : ∀ a b : Fin M.dim,
      (∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut},
       ∑ l : {k // k ∈ halfAnnulusInt M_cut K_cut}, w k l * F a b k l) ≤
      H * (2 * ((8 * m + 1 : ℕ) : ℝ) ^ 2) * (annulus2PiT M_cut K_cut / 2) := by
    intro a b
    let M_sym : {k // k ∈ halfAnnulusInt M_cut K_cut} → {k // k ∈ halfAnnulusInt M_cut K_cut} → ℝ :=
      fun k l => if InCutoffBand m k.1 l.1 then
        (H / 2) * ((freq2PiNorm k.1)⁻¹ ^ 2 + (freq2PiNorm l.1)⁻¹ ^ 2) else 0
    have hpt : ∀ k l, w k l * F a b k l ≤ w k l * M_sym k l := by
      intro k l
      refine mul_le_mul_of_nonneg_left ?_ (hw_nn k l)
      dsimp only [M_sym]
      by_cases hb : InCutoffBand m k.1 l.1
      · simp only [hb, ↓reduceIte]
        have hp_pos : 0 < freq2PiNorm k.1 := lt_of_lt_of_le hM_pos (mem_halfAnnulusInt_ge_M hM_pos.le k.2).1
        have hq_pos : 0 < freq2PiNorm l.1 := lt_of_lt_of_le hM_pos (mem_halfAnnulusInt_ge_M hM_pos.le l.2).1
        have hamgm : (freq2PiNorm k.1 * freq2PiNorm l.1)⁻¹ ≤
            (1 / 2 : ℝ) * ((freq2PiNorm k.1)⁻¹ ^ 2 + (freq2PiNorm l.1)⁻¹ ^ 2) := by
          rw [mul_inv]; nlinarith [sq_nonneg ((freq2PiNorm k.1)⁻¹ - (freq2PiNorm l.1)⁻¹)]
        calc F a b k l ≤ H / (freq2PiNorm k.1 * freq2PiNorm l.1) := hband a b k l hb
          _ = H * (freq2PiNorm k.1 * freq2PiNorm l.1)⁻¹ := div_eq_mul_inv _ _
          _ ≤ H * ((1 / 2 : ℝ) * ((freq2PiNorm k.1)⁻¹ ^ 2 + (freq2PiNorm l.1)⁻¹ ^ 2)) :=
              mul_le_mul_of_nonneg_left hamgm hH
          _ = (H / 2) * ((freq2PiNorm k.1)⁻¹ ^ 2 + (freq2PiNorm l.1)⁻¹ ^ 2) := by ring
      · simp only [hb, ↓reduceIte, hfar a b k l hb, le_rfl]
    have hMsym : ∀ k l, M_sym k l = M_sym l k := fun k l => by
      dsimp only [M_sym]
      by_cases hb : InCutoffBand m k.1 l.1
      · have hb' : InCutoffBand m l.1 k.1 := (hband_sym k.1 l.1).mp hb
        simp only [hb, hb', ↓reduceIte]; ring
      · have hb' : ¬ InCutoffBand m l.1 k.1 := fun h => hb ((hband_sym k.1 l.1).mpr h)
        simp only [hb, hb', ↓reduceIte]
    have hsym_eval :
        (∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut},
         ∑ l : {k // k ∈ halfAnnulusInt M_cut K_cut}, w k l * M_sym k l) =
        ∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut},
        ∑ l : {k // k ∈ halfAnnulusInt M_cut K_cut}, M_sym k l := by
      have hswap :
          (∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut},
           ∑ l : {k // k ∈ halfAnnulusInt M_cut K_cut}, w k l * M_sym k l) =
          ∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut},
          ∑ l : {k // k ∈ halfAnnulusInt M_cut K_cut}, w l k * M_sym k l := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hMsym l k]
      have h2 : 2 * (∑ k, ∑ l, w k l * M_sym k l) =
          ∑ k, ∑ l, (w k l + w l k) * M_sym k l := by
        calc 2 * (∑ k, ∑ l, w k l * M_sym k l)
            = (∑ k, ∑ l, w k l * M_sym k l) + (∑ k, ∑ l, w k l * M_sym k l) := two_mul _
          _ = (∑ k, ∑ l, w k l * M_sym k l) + (∑ k, ∑ l, w l k * M_sym k l) := by rw [← hswap]
          _ = ∑ k, ∑ l, (w k l * M_sym k l + w l k * M_sym k l) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ => (Finset.sum_add_distrib).symm
          _ = ∑ k, ∑ l, (w k l + w l k) * M_sym k l := by
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      simp_rw [hw_sym] at h2
      have h2' : (∑ k, ∑ l, (2 : ℝ) * M_sym k l) = 2 * ∑ k, ∑ l, M_sym k l := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      linarith
    have hMsym_sum :
        (∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut},
         ∑ l : {k // k ∈ halfAnnulusInt M_cut K_cut}, M_sym k l) =
        ∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut},
          ((bandFin k.1).card : ℝ) * (H * (freq2PiNorm k.1)⁻¹ ^ 2) := by
      have hsplit :
          (∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut},
           ∑ l : {k // k ∈ halfAnnulusInt M_cut K_cut}, M_sym k l) =
          (∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut},
           ∑ l : {k // k ∈ halfAnnulusInt M_cut K_cut},
            if InCutoffBand m k.1 l.1 then (H / 2) * (freq2PiNorm k.1)⁻¹ ^ 2 else 0) +
          (∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut},
           ∑ l : {k // k ∈ halfAnnulusInt M_cut K_cut},
            if InCutoffBand m k.1 l.1 then (H / 2) * (freq2PiNorm l.1)⁻¹ ^ 2 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        dsimp only [M_sym]; split_ifs <;> ring
      have hsecond :
          (∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut},
           ∑ l : {k // k ∈ halfAnnulusInt M_cut K_cut},
            if InCutoffBand m k.1 l.1 then (H / 2) * (freq2PiNorm l.1)⁻¹ ^ 2 else 0) =
          ∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut},
          ∑ l : {k // k ∈ halfAnnulusInt M_cut K_cut},
            if InCutoffBand m k.1 l.1 then (H / 2) * (freq2PiNorm k.1)⁻¹ ^ 2 else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        by_cases hb : InCutoffBand m k.1 l.1
        · simp only [hb, (hband_sym k.1 l.1).mp hb, ↓reduceIte]
        · have hb' : ¬ InCutoffBand m l.1 k.1 := fun h => hb ((hband_sym k.1 l.1).mpr h)
          simp only [hb, hb', ↓reduceIte]
      rw [hsplit, hsecond, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_add_distrib]
      have hcomb : (∑ l : {k // k ∈ halfAnnulusInt M_cut K_cut},
          ((if InCutoffBand m k.1 l.1 then (H / 2) * (freq2PiNorm k.1)⁻¹ ^ 2 else 0) +
           (if InCutoffBand m k.1 l.1 then (H / 2) * (freq2PiNorm k.1)⁻¹ ^ 2 else 0))) =
          ∑ _l ∈ bandFin k.1, (H * (freq2PiNorm k.1)⁻¹ ^ 2) := by
        dsimp only [bandFin]; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun l _ => by split_ifs <;> ring
      rw [hcomb, Finset.sum_const, nsmul_eq_mul]
    have hstep1 : (∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut},
        ∑ l : {k // k ∈ halfAnnulusInt M_cut K_cut}, w k l * F a b k l) ≤
        ∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut},
          ((bandFin k.1).card : ℝ) * (H * (freq2PiNorm k.1)⁻¹ ^ 2) := by
      calc _ ≤ ∑ k, ∑ l, w k l * M_sym k l :=
            Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hpt k l
        _ = ∑ k, ∑ l, M_sym k l := hsym_eval
        _ = _ := hMsym_sum
    have hstep2 : (∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut},
        ((bandFin k.1).card : ℝ) * (H * (freq2PiNorm k.1)⁻¹ ^ 2)) ≤
        H * (2 * ((8 * m + 1 : ℕ) : ℝ) ^ 2) * (annulus2PiT M_cut K_cut / 2) := by
      calc _ ≤ ∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut},
            (2 * ((8 * m + 1 : ℕ) : ℝ) ^ 2) * (H * (freq2PiNorm k.1)⁻¹ ^ 2) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hcast_band k.1) (mul_nonneg hH (sq_nonneg _))
        _ = H * (2 * ((8 * m + 1 : ℕ) : ℝ) ^ 2) *
              ∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut}, (freq2PiNorm k.1)⁻¹ ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = H * (2 * ((8 * m + 1 : ℕ) : ℝ) ^ 2) * (annulus2PiT M_cut K_cut / 2) := by rw [hhalf_T]
    exact hstep1.trans hstep2
  calc (∑ a : Fin M.dim, ∑ b : Fin M.dim, ∑ k, ∑ l, w k l * F a b k l)
      ≤ ∑ _a : Fin M.dim, ∑ _b : Fin M.dim,
          H * (2 * ((8 * m + 1 : ℕ) : ℝ) ^ 2) * (annulus2PiT M_cut K_cut / 2) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hab_le a b
    _ = (M.dim : ℝ) ^ 2 * H * (2 * ((8 * m + 1 : ℕ) : ℝ) ^ 2) * (annulus2PiT M_cut K_cut / 2) := by
        simp [Finset.sum_const, Fintype.card_fin]; ring

/-! ### 4. Discrete Parseval + 2D Discrete Sobolev for `eq:res2` (`v1.tex:515–537`) -/

/-- Exact discrete Parseval synthesis for frequency-weighted real-mode sums at arbitrary order `r`:
for ANY color-indexed coefficient vector `d : OrderedModeIdx M M_cut K_cut → ℝ`, frequency weights
`w : ℤ × ℤ → ℝ` bounded by `|w k| ≤ W_max` on `halfAnnulusInt M_cut K_cut`, and grid cutoff
`χ : Fin L × Fin L → ℝ` bounded by `|χ c| ≤ C_χ`,
`L⁻² ∑ c, ∑ a, (∑ σ k, d(a, σ, k) * w k * χ c * discreteRealMode L k σ c)² ≤ C_χ² * W_max² * ∑ i, (d i)²`! -/
public theorem discrete_weighted_mode_parseval_L2
    (M : PCMGroupRep) {L : ℕ} (hL : 0 < L)
    {M_cut K_cut : ℝ} (halias : K_cut < Real.pi * (L : ℝ))
    (χ : Fin L × Fin L → ℝ) {C_χ : ℝ} (hCχ : 0 ≤ C_χ) (hχ : ∀ c, |χ c| ≤ C_χ)
    (w : ℤ × ℤ → ℝ) {W_max : ℝ} (_hW : 0 ≤ W_max)
    (hw : ∀ k ∈ halfAnnulusInt M_cut K_cut, |w k| ≤ W_max)
    (d : OrderedModeIdx M M_cut K_cut → ℝ) :
    ((L : ℝ) ^ 2)⁻¹ *
      ∑ c : Fin L × Fin L, ∑ a : Fin M.dim,
        (∑ p : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut},
          d (a, p) * w p.2.1 * (χ c * discreteRealMode L p.2.1 p.1 c)) ^ 2 ≤
      C_χ ^ 2 * W_max ^ 2 * ∑ i : OrderedModeIdx M M_cut K_cut, (d i) ^ 2 := by
  by_cases hCχ0 : C_χ = 0
  · subst hCχ0
    have hχ0 : ∀ c, χ c = 0 := fun c => abs_le.mp (hχ c) |>.elim fun h1 h2 => by linarith
    simp [hχ0]
  · have hCχ_pos : 0 < C_χ := lt_of_le_of_ne hCχ (Ne.symm hCχ0)
    let χ₁ : Fin L × Fin L → ℝ := fun c => χ c / C_χ
    have hχ₁ : ∀ c, |χ₁ c| ≤ 1 := fun c => by
      dsimp only [χ₁]; rw [abs_div, abs_of_pos hCχ_pos, div_le_one hCχ_pos]; exact hχ c
    rw [Finset.sum_comm, Finset.mul_sum, Fintype.sum_prod_type]
    have ha_le : ∀ a : Fin M.dim,
        ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          (∑ p : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut},
            d (a, p) * w p.2.1 * (χ c * discreteRealMode L p.2.1 p.1 c)) ^ 2 ≤
          C_χ ^ 2 * W_max ^ 2 * ∑ p : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut}, (d (a, p)) ^ 2 := by
      intro a
      have hpull : ∀ c : Fin L × Fin L,
          (∑ p : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut},
            d (a, p) * w p.2.1 * (χ c * discreteRealMode L p.2.1 p.1 c)) ^ 2 =
          C_χ ^ 2 * (∑ p : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut},
            (d (a, p) * w p.2.1) * (χ₁ c * discreteRealMode L p.2.1 p.1 c)) ^ 2 := by
        intro c
        have hlin : (∑ p : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut},
            d (a, p) * w p.2.1 * (χ c * discreteRealMode L p.2.1 p.1 c)) =
            C_χ * ∑ p : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut},
              (d (a, p) * w p.2.1) * (χ₁ c * discreteRealMode L p.2.1 p.1 c) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
          dsimp only [χ₁]; field_simp [hCχ_pos.ne']
        rw [hlin, mul_pow]
      simp_rw [hpull, ← Finset.mul_sum]
      have hsyn := discrete_cutoff_parseval_synthesis hL halias χ₁ hχ₁ (fun p => d (a, p) * w p.2.1)
      have hcoeff : (∑ p : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut}, (d (a, p) * w p.2.1) ^ 2) ≤
          W_max ^ 2 * ∑ p : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut}, (d (a, p)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ => ?_
        rw [mul_pow, mul_comm (W_max ^ 2)]
        have hw2 : (w p.2.1) ^ 2 ≤ W_max ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) (hw p.2.1 p.2.2) 2; rwa [sq_abs] at this
        exact mul_le_mul_of_nonneg_left hw2 (sq_nonneg _)
      calc ((L : ℝ) ^ 2)⁻¹ * (C_χ ^ 2 * ∑ c, _)
          = C_χ ^ 2 * (((L : ℝ) ^ 2)⁻¹ * ∑ c, _) := by ring
        _ ≤ C_χ ^ 2 * ∑ p, (d (a, p) * w p.2.1) ^ 2 := mul_le_mul_of_nonneg_left hsyn (sq_nonneg _)
        _ ≤ C_χ ^ 2 * (W_max ^ 2 * ∑ p, (d (a, p)) ^ 2) := mul_le_mul_of_nonneg_left hcoeff (sq_nonneg _)
        _ = C_χ ^ 2 * W_max ^ 2 * ∑ p, (d (a, p)) ^ 2 := by ring
    calc (∑ a : Fin M.dim, ((L : ℝ) ^ 2)⁻¹ * ∑ c, _)
        ≤ ∑ a : Fin M.dim, C_χ ^ 2 * W_max ^ 2 * ∑ p, (d (a, p)) ^ 2 := Finset.sum_le_sum fun a _ => ha_le a
      _ = C_χ ^ 2 * W_max ^ 2 * ∑ a : Fin M.dim, ∑ p, (d (a, p)) ^ 2 := (Finset.mul_sum _ _ _).symm

/-- Order-`r` (`r = 1, 2`) discrete Parseval + 2D Sobolev grid `L²` bound for linear combinations
`u = ∑_i d_i f_i` (`∑ d_i² ≤ 1`, `v1.tex:515–537`):
given `K_cut < π L` and `64 π m ≤ K_cut` (`M_cut > 0`), for ANY `r ∈ {1, 2}`, the `r`-th
frequency-weighted mode synthesis (amplitude `p⁻¹ * (2π k_μ)^r` for `f_i` + cutoff derivative
factors `≤ 64 π m`) satisfies `L⁻² ∑_c U_{r, c}² ≤ C_r * K_cut ^ (2 * r - 2) * ∑ i, (d i)²`! -/
public theorem physMode_sobolev_grid_L2_r1_r2
    (M : PCMGroupRep) {L : ℕ} (hL : 0 < L)
    {M_cut K_cut : ℝ} (hM_pos : 0 < M_cut) (halias : K_cut < Real.pi * (L : ℝ))
    (χ : Fin L × Fin L → ℝ) {C_χ : ℝ} (hCχ : 0 ≤ C_χ) (hχ : ∀ c, |χ c| ≤ C_χ)
    (d : OrderedModeIdx M M_cut K_cut → ℝ) :
    -- Order `r = 1`: `w(k) = (freq2PiNorm k)⁻¹ * (2π k_μ)` has `|w(k)| ≤ 1 = K_cut ^ 0`
    (∀ μ : Fin 2,
      ((L : ℝ) ^ 2)⁻¹ *
        ∑ c : Fin L × Fin L, ∑ a : Fin M.dim,
          (∑ p : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut},
            d (a, p) * ((freq2PiNorm p.2.1)⁻¹ * (2 * Real.pi * if μ = 0 then (p.2.1.1 : ℝ) else (p.2.1.2 : ℝ))) *
              (χ c * discreteRealMode L p.2.1 p.1 c)) ^ 2 ≤
        C_χ ^ 2 * ∑ i : OrderedModeIdx M M_cut K_cut, (d i) ^ 2) ∧
    -- Order `r = 2`: `w(k) = (freq2PiNorm k)⁻¹ * (2π k_μ) * (2π k_ν)` has `|w(k)| ≤ K_cut`
    (∀ μ ν : Fin 2, 0 ≤ K_cut →
      ((L : ℝ) ^ 2)⁻¹ *
        ∑ c : Fin L × Fin L, ∑ a : Fin M.dim,
          (∑ p : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut},
            d (a, p) * ((freq2PiNorm p.2.1)⁻¹ *
              (2 * Real.pi * if μ = 0 then (p.2.1.1 : ℝ) else (p.2.1.2 : ℝ)) *
              (2 * Real.pi * if ν = 0 then (p.2.1.1 : ℝ) else (p.2.1.2 : ℝ))) *
              (χ c * discreteRealMode L p.2.1 p.1 c)) ^ 2 ≤
        C_χ ^ 2 * K_cut ^ 2 * ∑ i : OrderedModeIdx M M_cut K_cut, (d i) ^ 2) := by
  have hk_le : ∀ (μ : Fin 2) (k : ℤ × ℤ),
      |2 * Real.pi * if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ)| ≤ freq2PiNorm k := by
    intro μ k
    rw [freq2PiNorm_eq_norm2Pi]; unfold norm2Pi
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    split_ifs
    · calc |(k.1 : ℝ)| = Real.sqrt ((k.1 : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (k.2 : ℝ)])
    · calc |(k.2 : ℝ)| = Real.sqrt ((k.2 : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (k.1 : ℝ)])
  constructor
  · intro μ
    have hw : ∀ k ∈ halfAnnulusInt M_cut K_cut,
        |(freq2PiNorm k)⁻¹ * (2 * Real.pi * if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ))| ≤ 1 := by
      intro k hk
      have hp_pos : 0 < freq2PiNorm k := lt_of_lt_of_le hM_pos (mem_halfAnnulusInt_ge_M hM_pos.le hk).1
      rw [abs_mul, abs_of_pos (inv_pos.mpr hp_pos)]
      calc (freq2PiNorm k)⁻¹ * |2 * Real.pi * if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ)|
          ≤ (freq2PiNorm k)⁻¹ * freq2PiNorm k := mul_le_mul_of_nonneg_left (hk_le μ k) (by positivity)
        _ = 1 := inv_mul_cancel₀ hp_pos.ne'
    simpa [one_pow, mul_one] using
      discrete_weighted_mode_parseval_L2 M hL halias χ hCχ hχ
        (fun k => (freq2PiNorm k)⁻¹ * (2 * Real.pi * if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ)))
        zero_le_one hw d
  · intro μ ν hK_nn
    have hw : ∀ k ∈ halfAnnulusInt M_cut K_cut,
        |(freq2PiNorm k)⁻¹ * (2 * Real.pi * if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ)) *
          (2 * Real.pi * if ν = 0 then (k.1 : ℝ) else (k.2 : ℝ))| ≤ K_cut := by
      intro k hk
      have hp_pos : 0 < freq2PiNorm k := lt_of_lt_of_le hM_pos (mem_halfAnnulusInt_ge_M hM_pos.le hk).1
      have hp_le : freq2PiNorm k ≤ K_cut := mem_halfAnnulusInt_le_K hK_nn hk
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hp_pos)]
      calc (freq2PiNorm k)⁻¹ * |2 * Real.pi * if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ)| *
            |2 * Real.pi * if ν = 0 then (k.1 : ℝ) else (k.2 : ℝ)|
          ≤ (freq2PiNorm k)⁻¹ * freq2PiNorm k * freq2PiNorm k :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hk_le μ k) (by positivity))
              (hk_le ν k) (abs_nonneg _) (by positivity)
        _ = freq2PiNorm k := by field_simp [hp_pos.ne']
        _ ≤ K_cut := hp_le
    exact discrete_weighted_mode_parseval_L2 M hL halias χ hCχ hχ
      (fun k => (freq2PiNorm k)⁻¹ * (2 * Real.pi * if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ)) *
        (2 * Real.pi * if ν = 0 then (k.1 : ℝ) else (k.2 : ℝ)))
      hK_nn hw d

/-- End-to-end `eq:res2` Riesz + Cauchy–Schwarz + Sobolev assembly (`v1.tex:515–537`):
if a linear functional `R_det : OrderedModeIdx M M_cut K_cut → ℝ` obeys
`|∑ i, d i * R_det i| ≤ L⁻² ∑_c (U_{1, c}(d) * E_{1, c} + U_{2, c}(d) * E_{2, c})` where
`L⁻² ∑_c U_{1, c}(d)² ≤ C_1 * ∑ d_i²`, `L⁻² ∑_c U_{2, c}(d)² ≤ C_2 * K_cut² * ∑ d_i²`,
`L⁻² ∑_c E_{1, c}² ≤ (K_cut / L)² * V₁²`, and `L⁻² ∑_c E_{2, c}² ≤ L⁻² * V₂²`,
then by Cauchy–Schwarz + `ScreeningAnalysisV8.riesz_sum_sq_le`,
`∑ i, (R_det i)² ≤ (√C_1 * V₁ + √C_2 * V₂)² * (K_cut / L)²`! -/
public theorem res2_sum_sq_le_of_sobolev_and_riesz
    {ι : Type*} [Fintype ι] {L : ℕ} (hL : 1 ≤ L)
    (R_det : ι → ℝ) (U₁ U₂ : (ι → ℝ) → Fin L × Fin L → ℝ)
    (E₁ E₂ : Fin L × Fin L → ℝ)
    {C₁ C₂ K_cut V₁ V₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hK : 0 ≤ K_cut) (hV₁ : 0 ≤ V₁) (hV₂ : 0 ≤ V₂)
    (hlin : ∀ d : ι → ℝ,
      |∑ i : ι, d i * R_det i| ≤
        ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (|U₁ d c| * |E₁ c| + |U₂ d c| * |E₂ c|))
    (hU₁ : ∀ d : ι → ℝ, ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (U₁ d c) ^ 2 ≤ C₁ * ∑ i : ι, (d i) ^ 2)
    (hU₂ : ∀ d : ι → ℝ, ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (U₂ d c) ^ 2 ≤
      C₂ * K_cut ^ 2 * ∑ i : ι, (d i) ^ 2)
    (hE₁ : ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (E₁ c) ^ 2 ≤ (K_cut / (L : ℝ)) ^ 2 * V₁ ^ 2)
    (hE₂ : ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (E₂ c) ^ 2 ≤ ((L : ℝ)⁻¹) ^ 2 * V₂ ^ 2) :
    ∑ i : ι, (R_det i) ^ 2 ≤ ((Real.sqrt C₁ * V₁ + Real.sqrt C₂ * V₂) * (K_cut / (L : ℝ))) ^ 2 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  let M_bd : ℝ := (Real.sqrt C₁ * V₁ + Real.sqrt C₂ * V₂) * (K_cut / (L : ℝ))
  refine riesz_sum_sq_le R_det M_bd fun d hd => ?_
  have hcs : ∀ (a b : Fin L × Fin L → ℝ),
      ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, |a c| * |b c| ≤
        Real.sqrt (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (a c) ^ 2) *
        Real.sqrt (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (b c) ^ 2) := by
    intro a b
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L × Fin L))
      (fun c => |a c|) (fun c => |b c|)
    simp_rw [sq_abs] at hsq
    have h1 : (∑ c : Fin L × Fin L, |a c| * |b c|) ≤
        Real.sqrt (∑ c : Fin L × Fin L, (a c) ^ 2) * Real.sqrt (∑ c : Fin L × Fin L, (b c) ^ 2) := by
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))).symm.trans_le
        (Real.sqrt_le_sqrt hsq)
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ((L : ℝ) ^ 2)⁻¹)
    have hrhs : ((L : ℝ) ^ 2)⁻¹ * (Real.sqrt (∑ c, (a c) ^ 2) * Real.sqrt (∑ c, (b c) ^ 2)) =
        Real.sqrt (((L : ℝ) ^ 2)⁻¹ * ∑ c, (a c) ^ 2) *
        Real.sqrt (((L : ℝ) ^ 2)⁻¹ * ∑ c, (b c) ^ 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_inv, Real.sqrt_sq hL_pos.le]
      ring
    linarith
  have h1 := hlin d
  rw [Finset.sum_add_distrib, mul_add] at h1
  have hcs1 := hcs (U₁ d) E₁
  have hcs2 := hcs (U₂ d) E₂
  have hU1_bd : Real.sqrt (((L : ℝ) ^ 2)⁻¹ * ∑ c, (U₁ d c) ^ 2) ≤ Real.sqrt C₁ := by
    apply Real.sqrt_le_sqrt
    calc ((L : ℝ) ^ 2)⁻¹ * ∑ c, (U₁ d c) ^ 2 ≤ C₁ * ∑ i, (d i) ^ 2 := hU₁ d
      _ ≤ C₁ * 1 := mul_le_mul_of_nonneg_left hd hC₁
      _ = C₁ := mul_one _
  have hU2_bd : Real.sqrt (((L : ℝ) ^ 2)⁻¹ * ∑ c, (U₂ d c) ^ 2) ≤ Real.sqrt C₂ * K_cut := by
    have hle : ((L : ℝ) ^ 2)⁻¹ * ∑ c, (U₂ d c) ^ 2 ≤ C₂ * K_cut ^ 2 := by
      calc ((L : ℝ) ^ 2)⁻¹ * ∑ c, (U₂ d c) ^ 2 ≤ C₂ * K_cut ^ 2 * ∑ i, (d i) ^ 2 := hU₂ d
        _ ≤ C₂ * K_cut ^ 2 * 1 := mul_le_mul_of_nonneg_left hd (by positivity)
        _ = C₂ * K_cut ^ 2 := mul_one _
    calc Real.sqrt (((L : ℝ) ^ 2)⁻¹ * ∑ c, (U₂ d c) ^ 2)
        ≤ Real.sqrt (C₂ * K_cut ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt C₂ * K_cut := by rw [Real.sqrt_mul hC₂, Real.sqrt_sq hK]
  have hE1_bd : Real.sqrt (((L : ℝ) ^ 2)⁻¹ * ∑ c, (E₁ c) ^ 2) ≤ (K_cut / (L : ℝ)) * V₁ := by
    calc Real.sqrt (((L : ℝ) ^ 2)⁻¹ * ∑ c, (E₁ c) ^ 2)
        ≤ Real.sqrt ((K_cut / (L : ℝ)) ^ 2 * V₁ ^ 2) := Real.sqrt_le_sqrt hE₁
      _ = (K_cut / (L : ℝ)) * V₁ := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hK hL_pos.le), Real.sqrt_sq hV₁]
  have hE2_bd : Real.sqrt (((L : ℝ) ^ 2)⁻¹ * ∑ c, (E₂ c) ^ 2) ≤ (L : ℝ)⁻¹ * V₂ := by
    calc Real.sqrt (((L : ℝ) ^ 2)⁻¹ * ∑ c, (E₂ c) ^ 2)
        ≤ Real.sqrt (((L : ℝ)⁻¹) ^ 2 * V₂ ^ 2) := Real.sqrt_le_sqrt hE₂
      _ = (L : ℝ)⁻¹ * V₂ := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hL_pos.le), Real.sqrt_sq hV₂]
  have hp1 : Real.sqrt (((L : ℝ) ^ 2)⁻¹ * ∑ c, (U₁ d c) ^ 2) *
      Real.sqrt (((L : ℝ) ^ 2)⁻¹ * ∑ c, (E₁ c) ^ 2) ≤ Real.sqrt C₁ * ((K_cut / (L : ℝ)) * V₁) :=
    mul_le_mul hU1_bd hE1_bd (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hp2 : Real.sqrt (((L : ℝ) ^ 2)⁻¹ * ∑ c, (U₂ d c) ^ 2) *
      Real.sqrt (((L : ℝ) ^ 2)⁻¹ * ∑ c, (E₂ c) ^ 2) ≤ (Real.sqrt C₂ * K_cut) * ((L : ℝ)⁻¹ * V₂) :=
    mul_le_mul hU2_bd hE2_bd (Real.sqrt_nonneg _) (by positivity)
  have hrhs : Real.sqrt C₁ * ((K_cut / (L : ℝ)) * V₁) + (Real.sqrt C₂ * K_cut) * ((L : ℝ)⁻¹ * V₂) = M_bd := by
    dsimp only [M_bd]; rw [div_eq_mul_inv]; ring
  linarith

/-- Exact 2D discrete telescoping Sobolev-max embedding on an `R × R` subcell
(connecting fixed-grid Parseval `L²` sums to subcell maxima for `eq:res2`):
for ANY real function `f : ℕ × ℕ → ℝ` and ANY `p, q ≤ R`,
`|f (p, q)| ≤ |f (0, 0)| + ∑_{i < R} |f (i+1, 0) - f (i, 0)| + ∑_{j < R} |f (0, j+1) - f (0, j)|
  + ∑_{i < R} ∑_{j < R} |(f (i+1, j+1) - f (i+1, j)) - (f (i, j+1) - f (i, j))|`! -/
public theorem discrete_rect_pointwise_le_telescoping (R : ℕ) (f : ℕ × ℕ → ℝ)
    {p q : ℕ} (hp : p ≤ R) (hq : q ≤ R) :
    |f (p, q)| ≤
      |f (0, 0)| +
      ∑ i ∈ Finset.range R, |f (i + 1, 0) - f (i, 0)| +
      ∑ j ∈ Finset.range R, |f (0, j + 1) - f (0, j)| +
      ∑ i ∈ Finset.range R, ∑ j ∈ Finset.range R,
        |(f (i + 1, j + 1) - f (i + 1, j)) - (f (i, j + 1) - f (i, j))| := by
  have htel : f (p, q) =
      f (0, 0) +
      (∑ i ∈ Finset.range p, (f (i + 1, 0) - f (i, 0))) +
      (∑ j ∈ Finset.range q, (f (0, j + 1) - f (0, j))) +
      ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range q,
        ((f (i + 1, j + 1) - f (i + 1, j)) - (f (i, j + 1) - f (i, j))) := by
    have h1 : (∑ i ∈ Finset.range p, (f (i + 1, 0) - f (i, 0))) = f (p, 0) - f (0, 0) :=
      Finset.sum_range_sub (fun i => f (i, 0)) p
    have h2 : (∑ j ∈ Finset.range q, (f (0, j + 1) - f (0, j))) = f (0, q) - f (0, 0) :=
      Finset.sum_range_sub (fun j => f (0, j)) q
    have h3 : (∑ i ∈ Finset.range p, ∑ j ∈ Finset.range q,
        ((f (i + 1, j + 1) - f (i + 1, j)) - (f (i, j + 1) - f (i, j)))) =
        (f (p, q) - f (p, 0)) - (f (0, q) - f (0, 0)) := by
      have hinner : ∀ i : ℕ,
          (∑ j ∈ Finset.range q, ((f (i + 1, j + 1) - f (i + 1, j)) - (f (i, j + 1) - f (i, j)))) =
            (f (i + 1, q) - f (i + 1, 0)) - (f (i, q) - f (i, 0)) := fun i => by
        rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun j => f (i + 1, j)) q,
            Finset.sum_range_sub (fun j => f (i, j)) q]
      simp_rw [hinner]
      exact Finset.sum_range_sub (fun i => f (i, q) - f (i, 0)) p
    rw [h1, h2, h3]; ring
  rw [htel]
  have ha1 := abs_add_le
    (f (0, 0) + (∑ i ∈ Finset.range p, (f (i + 1, 0) - f (i, 0))) +
      ∑ j ∈ Finset.range q, (f (0, j + 1) - f (0, j)))
    (∑ i ∈ Finset.range p, ∑ j ∈ Finset.range q,
      ((f (i + 1, j + 1) - f (i + 1, j)) - (f (i, j + 1) - f (i, j))))
  have ha2 := abs_add_le
    (f (0, 0) + ∑ i ∈ Finset.range p, (f (i + 1, 0) - f (i, 0)))
    (∑ j ∈ Finset.range q, (f (0, j + 1) - f (0, j)))
  have ha3 := abs_add_le (f (0, 0)) (∑ i ∈ Finset.range p, (f (i + 1, 0) - f (i, 0)))
  have hs1 : |∑ i ∈ Finset.range p, (f (i + 1, 0) - f (i, 0))| ≤
      ∑ i ∈ Finset.range R, |f (i + 1, 0) - f (i, 0)| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hp) fun _ _ _ => abs_nonneg _)
  have hs2 : |∑ j ∈ Finset.range q, (f (0, j + 1) - f (0, j))| ≤
      ∑ j ∈ Finset.range R, |f (0, j + 1) - f (0, j)| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hq) fun _ _ _ => abs_nonneg _)
  have hs3 : |∑ i ∈ Finset.range p, ∑ j ∈ Finset.range q,
      ((f (i + 1, j + 1) - f (i + 1, j)) - (f (i, j + 1) - f (i, j)))| ≤
      ∑ i ∈ Finset.range R, ∑ j ∈ Finset.range R,
        |(f (i + 1, j + 1) - f (i + 1, j)) - (f (i, j + 1) - f (i, j))| := by
    calc _ ≤ ∑ i ∈ Finset.range p, |∑ j ∈ Finset.range q,
              ((f (i + 1, j + 1) - f (i + 1, j)) - (f (i, j + 1) - f (i, j)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range R,
            |(f (i + 1, j + 1) - f (i + 1, j)) - (f (i, j + 1) - f (i, j))| :=
          Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hq) fun _ _ _ => abs_nonneg _)
      _ ≤ ∑ i ∈ Finset.range R, ∑ j ∈ Finset.range R,
            |(f (i + 1, j + 1) - f (i + 1, j)) - (f (i, j + 1) - f (i, j))| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hp) fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => abs_nonneg _
  linarith

end PCMMassGap