-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.HalfAnnulusAndCutoff
public import PCMMassGap.Proofs.CutoffTrigBounds
public import PCMMassGap.Proofs.DiscreteTrigAndParseval
public import PCMMassGap.Proofs.ConcreteModeAssembly29
public import PCMMassGap.Proofs.ConcreteModeCalculus29
public import PCMMassGap.Proofs.ConcreteEqRes1And2Bounds29
public import PCMMassGap.Proofs.ConcretePhysicalLattice29
public import PCMMassGap.Proofs.ConcretePhysicalContact29
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.1–2.3 Physical `eq:res2` Discrete-Sobolev & Column Residual Bounds

Proves the concrete `eq:res2` column bounds (`v1.tex:515–537, 740–745`) on `jointCellMeasure M C`
for ALL FOUR normalized residual blocks (`ũ_i ∈ {f_i, p g_i}`, `F̃_j ∈ {d_S f_j, q d_S g_j}`):
1. **Arbitrary-order discrete difference calculus (`iterDiff`)** for `cutoffChiReal m`
   (`|Δ^steps χ| ≤ 16 (4π m |δ|)^|steps|`) and real trig modes (`modePhaseF`, `modePhaseG`) via
   complex exponential factorization.
2. **Shifted-phase discrete Parseval synthesis** (`shifted_weighted_mode_parseval_L2`, preserving
   exact `ℓ²` norm under `2×2` orthogonal phase rotation on `σ : Bool`) for both `f_i` (`T a`)
   and `p g_i` (`physModeGColor`).
3. **2D discrete telescoping subcell-oscillation `L²` bound** (`physMode_subcell_osc_L2_le`)
   combining `discrete_rect_pointwise_le_telescoping R` with `iterDiff` orders `r = 1..4`.
4. **End-to-end `eq:res2` column bounds** (`eq_res2_RDet_column_le`, `eq_res2_RNoise_column_le`)
   giving `∑_i E[|R̃(i, j)|²] ≤ P(B) (K / L)²` uniformly in `j`!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### 1. Iterated Forward Differences `iterDiff` & Complex Exponential Factorization -/

/-- Axis shift of `(z₁, z₂)` by `δ` along coordinate `μ : Fin 2`. -/
def axisShift2 (δ : ℝ) (μ : Fin 2) (z₁ z₂ : ℝ) : ℝ × ℝ :=
  if μ = 0 then (z₁ + δ, z₂) else (z₁, z₂ + δ)

/-- Iterated forward difference operator along a list of coordinate axes `steps : List (Fin 2)`. -/
def iterDiff (δ : ℝ) : List (Fin 2) → (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ
  | [], f, z₁, z₂ => f z₁ z₂
  | μ :: rest, f, z₁, z₂ =>
      let p := axisShift2 δ μ z₁ z₂
      iterDiff δ rest f p.1 p.2 - iterDiff δ rest f z₁ z₂

/-- Complex-valued iterated forward difference operator (for exact exponential factorization). -/
def iterDiffC (δ : ℝ) : List (Fin 2) → (ℝ → ℝ → ℂ) → ℝ → ℝ → ℂ
  | [], f, z₁, z₂ => f z₁ z₂
  | μ :: rest, f, z₁, z₂ =>
      let p := axisShift2 δ μ z₁ z₂
      iterDiffC δ rest f p.1 p.2 - iterDiffC δ rest f z₁ z₂

public lemma iterDiff_re_eq_iterDiffC (δ : ℝ) (steps : List (Fin 2)) (f : ℝ → ℝ → ℂ) (z₁ z₂ : ℝ) :
    iterDiff δ steps (fun x y => (f x y).re) z₁ z₂ = (iterDiffC δ steps f z₁ z₂).re := by
  induction steps generalizing z₁ z₂ with
  | nil => rfl
  | cons μ rest ih =>
    simp only [iterDiff, iterDiffC, Complex.sub_re]
    rw [ih, ih]

public lemma iterDiff_im_eq_iterDiffC (δ : ℝ) (steps : List (Fin 2)) (f : ℝ → ℝ → ℂ) (z₁ z₂ : ℝ) :
    iterDiff δ steps (fun x y => (f x y).im) z₁ z₂ = (iterDiffC δ steps f z₁ z₂).im := by
  induction steps generalizing z₁ z₂ with
  | nil => rfl
  | cons μ rest ih =>
    simp only [iterDiff, iterDiffC, Complex.sub_im]
    rw [ih, ih]

public lemma iterDiff_sum {ι : Type*} (s : Finset ι) (δ : ℝ) (steps : List (Fin 2))
    (c : ι → ℝ) (f : ι → ℝ → ℝ → ℝ) (z₁ z₂ : ℝ) :
    iterDiff δ steps (fun x y => ∑ q ∈ s, c q * f q x y) z₁ z₂ =
      ∑ q ∈ s, c q * iterDiff δ steps (f q) z₁ z₂ := by
  induction steps generalizing z₁ z₂ with
  | nil => rfl
  | cons μ rest ih =>
    simp only [iterDiff]
    rw [ih, ih, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => by ring

public lemma iterDiff_neg (δ : ℝ) (steps : List (Fin 2)) (f : ℝ → ℝ → ℝ) (z₁ z₂ : ℝ) :
    iterDiff δ steps (fun x y => -f x y) z₁ z₂ = -iterDiff δ steps f z₁ z₂ := by
  induction steps generalizing z₁ z₂ with
  | nil => rfl
  | cons μ rest ih => simp only [iterDiff]; rw [ih, ih]; ring

/-- Exact complex exponential difference identity:
`exp(i t) - 1 = (2 sin(t/2)) * exp(i (t/2 + π/2))`. -/
public lemma cexp_mul_I_sub_one_eq (t : ℝ) :
    Complex.exp ((t : ℂ) * Complex.I) - 1 =
      ((2 * Real.sin (t / 2) : ℝ) : ℂ) * Complex.exp (((t / 2 + Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [Real.cos_add_pi_div_two]
    have h2 := Real.cos_two_mul (t / 2)
    have hsc := Real.sin_sq_add_cos_sq (t / 2)
    have ht : 2 * (t / 2) = t := by ring
    rw [ht] at h2; nlinarith
  · simp only [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [Real.sin_add_pi_div_two]
    have h2 := Real.sin_two_mul (t / 2)
    have ht : 2 * (t / 2) = t := by ring
    rw [ht] at h2; linarith

/-- Real frequency multiplier for `iterDiff δ steps` on frequency `k : ℤ × ℤ`. -/
noncomputable def iterDiffWeight (δ : ℝ) (k : ℤ × ℤ) : List (Fin 2) → ℝ
  | [] => 1
  | μ :: rest =>
      2 * Real.sin (Real.pi * (if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ)) * δ) * iterDiffWeight δ k rest

/-- Phase shift for `iterDiff δ steps` on frequency `k : ℤ × ℤ`. -/
noncomputable def iterDiffPhase (δ : ℝ) (k : ℤ × ℤ) : List (Fin 2) → ℝ
  | [] => 0
  | μ :: rest =>
      (Real.pi * (if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ)) * δ + Real.pi / 2) + iterDiffPhase δ k rest

/-- Exact closed form of `iterDiffC δ steps` on `fun z₁ z₂ => exp(i (2π (k₁ z₁ + k₂ z₂) + α))`! -/
public theorem iterDiffC_exp_2d_eq (δ : ℝ) (k : ℤ × ℤ) (α : ℝ) (steps : List (Fin 2)) (z₁ z₂ : ℝ) :
    iterDiffC δ steps (fun x y => Complex.exp (((2 * Real.pi * ((k.1 : ℝ) * x + (k.2 : ℝ) * y) + α : ℝ) : ℂ) * Complex.I)) z₁ z₂ =
      ((iterDiffWeight δ k steps : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * z₂) + α + iterDiffPhase δ k steps : ℝ) : ℂ) * Complex.I) := by
  induction steps generalizing z₁ z₂ with
  | nil => simp [iterDiffC, iterDiffWeight, iterDiffPhase]
  | cons μ rest ih =>
    simp only [iterDiffC, iterDiffWeight, iterDiffPhase]
    rw [ih, ih]
    set p := axisShift2 δ μ z₁ z₂
    set θ := 2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * z₂) + α + iterDiffPhase δ k rest
    set kμ : ℝ := if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ)
    have hp_θ : 2 * Real.pi * ((k.1 : ℝ) * p.1 + (k.2 : ℝ) * p.2) + α + iterDiffPhase δ k rest =
        θ + 2 * Real.pi * kμ * δ := by
      dsimp only [p, axisShift2, θ, kμ]; split_ifs <;> ring
    rw [hp_θ]
    have hsplit : Complex.exp (((θ + 2 * Real.pi * kμ * δ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 * Real.pi * kμ * δ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((θ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hsplit, ← mul_sub, ← sub_one_mul, cexp_mul_I_sub_one_eq (2 * Real.pi * kμ * δ)]
    have hhalf : 2 * Real.pi * kμ * δ / 2 = Real.pi * kμ * δ := by ring
    rw [hhalf]
    have hexp_comb :
        Complex.exp (((Real.pi * kμ * δ + Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((θ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * z₂) + α +
          (Real.pi * kμ * δ + Real.pi / 2 + iterDiffPhase δ k rest) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; dsimp only [θ]; push_cast; ring
    calc ((iterDiffWeight δ k rest : ℝ) : ℂ) *
          (((2 * Real.sin (Real.pi * kμ * δ) : ℝ) : ℂ) *
            Complex.exp (((Real.pi * kμ * δ + Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((θ : ℝ) : ℂ) * Complex.I))
        = ((2 * Real.sin (Real.pi * kμ * δ) : ℝ) : ℂ) * ((iterDiffWeight δ k rest : ℝ) : ℂ) *
            (Complex.exp (((Real.pi * kμ * δ + Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((θ : ℝ) : ℂ) * Complex.I)) := by ring
      _ = ((2 * Real.sin (Real.pi * kμ * δ) * iterDiffWeight δ k rest : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * z₂) + α +
              (Real.pi * kμ * δ + Real.pi / 2 + iterDiffPhase δ k rest) : ℝ) : ℂ) * Complex.I) := by
            rw [hexp_comb, ← Complex.ofReal_mul]

/-- Exact bound `|iterDiffWeight δ k steps| ≤ (norm2Pi k * |δ|) ^ steps.length`! -/
public lemma abs_iterDiffWeight_le_norm2Pi (δ : ℝ) (k : ℤ × ℤ) (steps : List (Fin 2)) :
    |iterDiffWeight δ k steps| ≤ (norm2Pi k * |δ|) ^ steps.length := by
  induction steps with
  | nil => simp [iterDiffWeight]
  | cons μ rest ih =>
    simp only [iterDiffWeight, List.length_cons, pow_succ']
    rw [abs_mul (2 * Real.sin _)]
    have h1 : |2 * Real.sin (Real.pi * (if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ)) * δ)| ≤ norm2Pi k * |δ| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hsin := Real.abs_sin_le_abs (x := Real.pi * (if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ)) * δ)
      have hk_le : |2 * Real.pi * (if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ))| ≤ norm2Pi k := by
        unfold norm2Pi; rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        split_ifs
        · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (k.2 : ℝ)])
        · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (k.1 : ℝ)])
      calc 2 * |Real.sin (Real.pi * (if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ)) * δ)|
          ≤ 2 * |Real.pi * (if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ)) * δ| :=
            mul_le_mul_of_nonneg_left hsin (by norm_num)
        _ = |2 * Real.pi * (if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ))| * |δ| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos Real.pi_pos,
              abs_of_pos (by positivity : 0 < 2 * Real.pi)]; ring
        _ ≤ norm2Pi k * |δ| := mul_le_mul_of_nonneg_right hk_le (abs_nonneg _)
    exact mul_le_mul h1 ih (abs_nonneg _) (by unfold norm2Pi; positivity)

/-- Exact bound on `iterDiff δ steps (cutoffChiReal m)` of ANY order `steps.length` (`v1.tex:515`)! -/
public theorem cutoffChiReal_iterDiff_le (m : ℕ) (δ : ℝ) (steps : List (Fin 2)) (z₁ z₂ : ℝ) :
    |iterDiff δ steps (cutoffChiReal m) z₁ z₂| ≤ 16 * (4 * Real.pi * (m : ℝ) * |δ|) ^ steps.length := by
  obtain ⟨c2, hc2_rep, hc2_l1⟩ := cutoffChiReal_fourier_2d m
  have hfun : cutoffChiReal m = fun x y => ∑ q ∈ cutoffBox2 m, c2 q * Real.cos (2 * Real.pi * ((q.1 : ℝ) * x + (q.2 : ℝ) * y)) := by
    funext x y; exact hc2_rep x y
  rw [hfun, iterDiff_sum]
  have hcos_le : ∀ q ∈ cutoffBox2 m,
      |iterDiff δ steps (fun x y => Real.cos (2 * Real.pi * ((q.1 : ℝ) * x + (q.2 : ℝ) * y))) z₁ z₂| ≤
        (4 * Real.pi * (m : ℝ) * |δ|) ^ steps.length := by
    intro q hq
    rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
    rcases Finset.mem_Icc.mp hq1 with ⟨_, _⟩; rcases Finset.mem_Icc.mp hq2 with ⟨_, _⟩
    have hq1_le : |(q.1 : ℝ)| ≤ 2 * (m : ℝ) := by rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
    have hq2_le : |(q.2 : ℝ)| ≤ 2 * (m : ℝ) := by rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
    have hre : (fun x y => Real.cos (2 * Real.pi * ((q.1 : ℝ) * x + (q.2 : ℝ) * y))) =
        fun x y => (Complex.exp (((2 * Real.pi * ((q.1 : ℝ) * x + (q.2 : ℝ) * y) + 0 : ℝ) : ℂ) * Complex.I)).re := by
      funext x y; rw [Complex.exp_ofReal_mul_I_re, add_zero]
    rw [hre, iterDiff_re_eq_iterDiffC, iterDiffC_exp_2d_eq]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re, abs_mul]
    have hw_le : |iterDiffWeight δ q steps| ≤ (4 * Real.pi * (m : ℝ) * |δ|) ^ steps.length := by
      clear hre
      induction steps with
      | nil => simp [iterDiffWeight]
      | cons μ rest ih =>
        simp only [iterDiffWeight, List.length_cons, pow_succ']
        rw [abs_mul (2 * Real.sin _)]
        have h1 : |2 * Real.sin (Real.pi * (if μ = 0 then (q.1 : ℝ) else (q.2 : ℝ)) * δ)| ≤
            4 * Real.pi * (m : ℝ) * |δ| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hsin := Real.abs_sin_le_abs (x := Real.pi * (if μ = 0 then (q.1 : ℝ) else (q.2 : ℝ)) * δ)
          have hqμ : |(if μ = 0 then (q.1 : ℝ) else (q.2 : ℝ))| ≤ 2 * (m : ℝ) := by
            split_ifs <;> assumption
          calc 2 * |Real.sin _| ≤ 2 * |Real.pi * (if μ = 0 then (q.1 : ℝ) else (q.2 : ℝ)) * δ| :=
                mul_le_mul_of_nonneg_left hsin (by norm_num)
            _ = 2 * Real.pi * |(if μ = 0 then (q.1 : ℝ) else (q.2 : ℝ))| * |δ| := by
                rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]; ring
            _ ≤ 2 * Real.pi * (2 * (m : ℝ)) * |δ| := by gcongr
            _ = 4 * Real.pi * (m : ℝ) * |δ| := by ring
        exact mul_le_mul h1 ih (abs_nonneg _) (by positivity)
    exact (mul_le_mul hw_le (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  calc |∑ q ∈ cutoffBox2 m, _|
      ≤ ∑ q ∈ cutoffBox2 m, |c2 q| * (4 * Real.pi * (m : ℝ) * |δ|) ^ steps.length := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hcos_le q hq) (abs_nonneg _)
    _ = (∑ q ∈ cutoffBox2 m, |c2 q|) * (4 * Real.pi * (m : ℝ) * |δ|) ^ steps.length := (Finset.sum_mul _ _ _).symm
    _ ≤ 16 * (4 * Real.pi * (m : ℝ) * |δ|) ^ steps.length := mul_le_mul_of_nonneg_right hc2_l1 (by positivity)

/-- Exact closed form of `iterDiff δ steps` on `modePhaseF` and `modePhaseG`! -/
public theorem iterDiff_modePhase_eq (δ : ℝ) (k : ℤ × ℤ) (α : ℝ) (isG σ : Bool)
    (steps : List (Fin 2)) (z₁ z₂ : ℝ) :
    iterDiff δ steps (fun x y => if isG then modePhaseG σ (2 * Real.pi * ((k.1 : ℝ) * x + (k.2 : ℝ) * y) + α)
      else modePhaseF σ (2 * Real.pi * ((k.1 : ℝ) * x + (k.2 : ℝ) * y) + α)) z₁ z₂ =
    iterDiffWeight δ k steps *
      (if isG then modePhaseG σ (2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * z₂) + α + iterDiffPhase δ k steps)
       else modePhaseF σ (2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * z₂) + α + iterDiffPhase δ k steps)) := by
  have hre := iterDiff_re_eq_iterDiffC δ steps
    (fun x y => Complex.exp (((2 * Real.pi * ((k.1 : ℝ) * x + (k.2 : ℝ) * y) + α : ℝ) : ℂ) * Complex.I)) z₁ z₂
  have him := iterDiff_im_eq_iterDiffC δ steps
    (fun x y => Complex.exp (((2 * Real.pi * ((k.1 : ℝ) * x + (k.2 : ℝ) * y) + α : ℝ) : ℂ) * Complex.I)) z₁ z₂
  rw [iterDiffC_exp_2d_eq] at hre him
  simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hre him
  cases isG <;> cases σ
  · simpa [modePhaseF] using hre
  · simpa [modePhaseF] using him
  · simpa [modePhaseG] using him
  · simp only [modePhaseG, ↓reduceIte]
    rw [iterDiff_neg, hre]; ring

/-! ### 2. Shifted-Phase Discrete Parseval Synthesis (`modePhaseF` & `modePhaseG`) -/

/-- Exact Parseval synthesis for phase-shifted `modePhaseF` / `modePhaseG` modes on `Fin L × Fin L`:
each `(k, σ)` pair undergoes a `2×2` orthogonal rotation preserving `∑_σ d²` identically! -/
public theorem shifted_weighted_mode_parseval_L2
    (M : PCMGroupRep) {L : ℕ} (hL : 0 < L)
    {M_cut K_cut : ℝ} (halias : K_cut < Real.pi * (L : ℝ))
    (χ : Fin L × Fin L → ℝ) {C_χ : ℝ} (hCχ : 0 ≤ C_χ) (hχ : ∀ c, |χ c| ≤ C_χ)
    (w φ : ℤ × ℤ → ℝ) {W_max : ℝ} (hW : 0 ≤ W_max)
    (hw : ∀ k ∈ halfAnnulusInt M_cut K_cut, |w k| ≤ W_max)
    (isG : Bool)
    (d : OrderedModeIdx M M_cut K_cut → ℝ) :
    ((L : ℝ) ^ 2)⁻¹ *
      ∑ c : Fin L × Fin L, ∑ a : Fin M.dim,
        (∑ p : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut},
          d (a, p) * w p.2.1 * (χ c * Real.sqrt 2 *
            (if isG then modePhaseG p.1 (2 * Real.pi * ((p.2.1.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (p.2.1.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + φ p.2.1)
             else modePhaseF p.1 (2 * Real.pi * ((p.2.1.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (p.2.1.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + φ p.2.1)))) ^ 2 ≤
      C_χ ^ 2 * W_max ^ 2 * ∑ i : OrderedModeIdx M M_cut K_cut, (d i) ^ 2 := by
  -- Define rotated coefficients `d_rot` preserving `∑ σ, (d_rot (a, (σ, k)))² = ∑ σ, (d (a, (σ, k)))²`!
  let d_rot : OrderedModeIdx M M_cut K_cut → ℝ := fun i =>
    let a := i.1; let σ := i.2.1; let k := i.2.2
    if isG then
      if σ then d (a, (false, k)) * Real.cos (φ k.1) + d (a, (true, k)) * Real.sin (φ k.1)
      else d (a, (false, k)) * Real.sin (φ k.1) - d (a, (true, k)) * Real.cos (φ k.1)
    else
      if σ then -d (a, (false, k)) * Real.sin (φ k.1) + d (a, (true, k)) * Real.cos (φ k.1)
      else d (a, (false, k)) * Real.cos (φ k.1) + d (a, (true, k)) * Real.sin (φ k.1)
  have hrot_eq : ∀ (c : Fin L × Fin L) (a : Fin M.dim),
      (∑ p : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut},
        d (a, p) * w p.2.1 * (χ c * Real.sqrt 2 *
          (if isG then modePhaseG p.1 (2 * Real.pi * ((p.2.1.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (p.2.1.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + φ p.2.1)
           else modePhaseF p.1 (2 * Real.pi * ((p.2.1.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (p.2.1.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + φ p.2.1)))) =
      ∑ p : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut},
        d_rot (a, p) * w p.2.1 * (χ c * discreteRealMode L p.2.1 p.1 c) := by
    intro c a
    conv_lhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
    conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_bool, Fintype.sum_bool]
    unfold discreteRealMode modePhaseF modePhaseG
    dsimp only [d_rot]
    have hθ : 2 * Real.pi * ((k.1.1 : ℝ) * (c.1.1 : ℝ) + (k.1.2 : ℝ) * (c.2.1 : ℝ)) / (L : ℝ) =
        2 * Real.pi * ((k.1.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (k.1.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) := by ring
    rw [hθ]
    cases isG <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      rw [Real.cos_add, Real.sin_add] <;> ring
  have hrot_norm : (∑ i : OrderedModeIdx M M_cut K_cut, (d_rot i) ^ 2) =
      ∑ i : OrderedModeIdx M M_cut K_cut, (d i) ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_lhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
    conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_bool, Fintype.sum_bool]; dsimp only [d_rot]
    have hsc := Real.sin_sq_add_cos_sq (φ k.1)
    cases isG <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · calc (-d (a, (false, k)) * Real.sin (φ k.1) + d (a, (true, k)) * Real.cos (φ k.1)) ^ 2 +
            (d (a, (false, k)) * Real.cos (φ k.1) + d (a, (true, k)) * Real.sin (φ k.1)) ^ 2
          = (d (a, (true, k)) ^ 2 + d (a, (false, k)) ^ 2) * (Real.sin (φ k.1) ^ 2 + Real.cos (φ k.1) ^ 2) := by ring
        _ = d (a, (true, k)) ^ 2 + d (a, (false, k)) ^ 2 := by rw [hsc, mul_one]
    · calc (d (a, (false, k)) * Real.cos (φ k.1) + d (a, (true, k)) * Real.sin (φ k.1)) ^ 2 +
            (d (a, (false, k)) * Real.sin (φ k.1) - d (a, (true, k)) * Real.cos (φ k.1)) ^ 2
          = (d (a, (true, k)) ^ 2 + d (a, (false, k)) ^ 2) * (Real.sin (φ k.1) ^ 2 + Real.cos (φ k.1) ^ 2) := by ring
        _ = d (a, (true, k)) ^ 2 + d (a, (false, k)) ^ 2 := by rw [hsc, mul_one]
  simp_rw [hrot_eq]
  rw [← hrot_norm]
  exact discrete_weighted_mode_parseval_L2 M hL halias χ hCχ hχ w hW hw d_rot

/-! ### 3. Discrete Product Rule `iterDiff_mul_eq_leibnizSplits` & `iterDiff` `L²` Synthesis for `f_i` and `p g_i` -/

/-- Each term in the iterated discrete Leibniz expansion of `iterDiff δ steps (f * g)`:
(steps of `f`, shifts of `f`, steps of `g`). -/
def leibnizSplits : List (Fin 2) → List (List (Fin 2) × List (Fin 2) × List (Fin 2))
  | [] => [([], [], [])]
  | μ :: rest =>
      (leibnizSplits rest).map (fun t => (t.1, μ :: t.2.1, μ :: t.2.2)) ++
      (leibnizSplits rest).map (fun t => (μ :: t.1, t.2.1, t.2.2))

/-- Shift `(z₁, z₂)` by `δ` along a list of axes. -/
def shiftAxes (δ : ℝ) : List (Fin 2) → ℝ × ℝ → ℝ × ℝ
  | [], p => p
  | μ :: rest, p => shiftAxes δ rest (axisShift2 δ μ p.1 p.2)

public lemma leibnizSplits_length (steps : List (Fin 2)) :
    (leibnizSplits steps).length = 2 ^ steps.length := by
  induction steps with
  | nil => rfl
  | cons μ rest ih => simp [leibnizSplits, ih, pow_succ]; ring

public lemma leibnizSplits_sum_len (steps : List (Fin 2)) :
    ∀ t ∈ leibnizSplits steps, t.1.length + t.2.2.length = steps.length := by
  induction steps with
  | nil => intro t ht; simp [leibnizSplits] at ht; subst ht; rfl
  | cons μ rest ih =>
    intro t ht
    simp only [leibnizSplits, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · have := ih s hs; simp only [List.length_cons]; omega
    · have := ih s hs; simp only [List.length_cons]; omega

/-- Exact discrete Leibniz expansion of `iterDiff δ steps (fun x y => f x y * g x y)`! -/
public theorem iterDiff_mul_eq_leibnizSplits (δ : ℝ) (steps : List (Fin 2))
    (f g : ℝ → ℝ → ℝ) (z₁ z₂ : ℝ) :
    iterDiff δ steps (fun x y => f x y * g x y) z₁ z₂ =
      ((leibnizSplits steps).map fun t =>
        let pf := shiftAxes δ t.2.1 (z₁, z₂)
        iterDiff δ t.1 f pf.1 pf.2 * iterDiff δ t.2.2 g z₁ z₂).sum := by
  induction steps generalizing f g z₁ z₂ with
  | nil => simp [iterDiff, leibnizSplits, shiftAxes]
  | cons μ rest ih =>
    have hstep : ∀ x y,
        f (axisShift2 δ μ x y).1 (axisShift2 δ μ x y).2 * g (axisShift2 δ μ x y).1 (axisShift2 δ μ x y).2 - f x y * g x y =
        f (axisShift2 δ μ x y).1 (axisShift2 δ μ x y).2 * (g (axisShift2 δ μ x y).1 (axisShift2 δ μ x y).2 - g x y) +
        (f (axisShift2 δ μ x y).1 (axisShift2 δ μ x y).2 - f x y) * g x y := fun x y => by ring
    have hcomm : ∀ (h : ℝ → ℝ → ℝ),
        iterDiff δ (μ :: rest) h z₁ z₂ =
        iterDiff δ rest (fun x y => h (axisShift2 δ μ x y).1 (axisShift2 δ μ x y).2 - h x y) z₁ z₂ := by
      intro h
      clear ih
      induction rest generalizing z₁ z₂ with
      | nil => rfl
      | cons ν rest' ih' =>
        simp only [iterDiff]
        have hax_comm : ∀ x y,
            axisShift2 δ μ (axisShift2 δ ν x y).1 (axisShift2 δ ν x y).2 =
            axisShift2 δ ν (axisShift2 δ μ x y).1 (axisShift2 δ μ x y).2 := fun x y => by
          unfold axisShift2; split_ifs <;> exact Prod.ext (by ring) (by ring)
        have h1 := ih' (axisShift2 δ ν z₁ z₂).1 (axisShift2 δ ν z₁ z₂).2
        have h2 := ih' z₁ z₂
        simp only [iterDiff] at h1 h2
        rw [← h1, ← h2]
        have hshift_eq :
            iterDiff δ rest' h (axisShift2 δ μ (axisShift2 δ ν z₁ z₂).1 (axisShift2 δ ν z₁ z₂).2).1
              (axisShift2 δ μ (axisShift2 δ ν z₁ z₂).1 (axisShift2 δ ν z₁ z₂).2).2 =
            iterDiff δ rest' h (axisShift2 δ ν (axisShift2 δ μ z₁ z₂).1 (axisShift2 δ μ z₁ z₂).2).1
              (axisShift2 δ ν (axisShift2 δ μ z₁ z₂).1 (axisShift2 δ μ z₁ z₂).2).2 := by
          rw [hax_comm]
        rw [hshift_eq]; ring
    have hadd_diff : ∀ (h₁ h₂ : ℝ → ℝ → ℝ) (x y : ℝ),
        iterDiff δ rest (fun a b => h₁ a b + h₂ a b) x y =
        iterDiff δ rest h₁ x y + iterDiff δ rest h₂ x y := by
      intro h₁ h₂
      clear ih hcomm
      induction rest with
      | nil => intro x y; rfl
      | cons ν rest' ih' => intro x y; simp only [iterDiff]; rw [ih', ih']; ring
    rw [hcomm (fun x y => f x y * g x y)]
    have hfun : (fun x y => f (axisShift2 δ μ x y).1 (axisShift2 δ μ x y).2 *
          g (axisShift2 δ μ x y).1 (axisShift2 δ μ x y).2 - f x y * g x y) =
        fun x y =>
          f (axisShift2 δ μ x y).1 (axisShift2 δ μ x y).2 * (g (axisShift2 δ μ x y).1 (axisShift2 δ μ x y).2 - g x y) +
          (f (axisShift2 δ μ x y).1 (axisShift2 δ μ x y).2 - f x y) * g x y := funext fun x => funext fun y => hstep x y
    rw [hfun, hadd_diff]
    rw [ih (fun x y => f (axisShift2 δ μ x y).1 (axisShift2 δ μ x y).2)
           (fun x y => g (axisShift2 δ μ x y).1 (axisShift2 δ μ x y).2 - g x y),
        ih (fun x y => f (axisShift2 δ μ x y).1 (axisShift2 δ μ x y).2 - f x y) g]
    simp only [leibnizSplits, List.map_append, List.sum_append, List.map_map]
    congr 1
    · congr 1; apply List.map_congr_left; intro t _
      simp only [Function.comp_apply, shiftAxes]
      have hshift_f : ∀ (s1 s2 : List (Fin 2)) (p : ℝ × ℝ),
          iterDiff δ s1 (fun x y => f (axisShift2 δ μ x y).1 (axisShift2 δ μ x y).2)
            (shiftAxes δ s2 p).1 (shiftAxes δ s2 p).2 =
          iterDiff δ s1 f (shiftAxes δ s2 (axisShift2 δ μ p.1 p.2)).1
            (shiftAxes δ s2 (axisShift2 δ μ p.1 p.2)).2 := by
        intro s1 s2 p
        have hshift_comm : ∀ (l : List (Fin 2)) (q : ℝ × ℝ),
            axisShift2 δ μ (shiftAxes δ l q).1 (shiftAxes δ l q).2 = shiftAxes δ l (axisShift2 δ μ q.1 q.2) := by
          intro l; induction l with
          | nil => intro q; rfl
          | cons ν l' ihl =>
            intro q; simp only [shiftAxes]
            have hax : axisShift2 δ μ (axisShift2 δ ν q.1 q.2).1 (axisShift2 δ ν q.1 q.2).2 =
                axisShift2 δ ν (axisShift2 δ μ q.1 q.2).1 (axisShift2 δ μ q.1 q.2).2 := by
              unfold axisShift2; split_ifs <;> exact Prod.ext (by ring) (by ring)
            rw [ihl, hax]
        have hiter_shift : ∀ (l : List (Fin 2)) (x y : ℝ),
            iterDiff δ l (fun a b => f (axisShift2 δ μ a b).1 (axisShift2 δ μ a b).2) x y =
            iterDiff δ l f (axisShift2 δ μ x y).1 (axisShift2 δ μ x y).2 := by
          intro l; induction l with
          | nil => intro x y; rfl
          | cons ν l' ihl =>
            intro x y; simp only [iterDiff]
            have hax : axisShift2 δ μ (axisShift2 δ ν x y).1 (axisShift2 δ ν x y).2 =
                axisShift2 δ ν (axisShift2 δ μ x y).1 (axisShift2 δ μ x y).2 := by
              unfold axisShift2; split_ifs <;> exact Prod.ext (by ring) (by ring)
            rw [ihl, ihl, hax]
        rw [hiter_shift, hshift_comm]
      have hcomm_g : iterDiff δ t.2.2 (fun x y => g (axisShift2 δ μ x y).1 (axisShift2 δ μ x y).2 - g x y) z₁ z₂ =
          iterDiff δ (μ :: t.2.2) g z₁ z₂ := by
        have hg : ∀ (l : List (Fin 2)) (x y : ℝ),
            iterDiff δ (μ :: l) g x y =
            iterDiff δ l (fun a b => g (axisShift2 δ μ a b).1 (axisShift2 δ μ a b).2 - g a b) x y := by
          intro l; induction l with
          | nil => intro x y; rfl
          | cons ν l' ihl =>
            intro x y; simp only [iterDiff]
            have hax : axisShift2 δ μ (axisShift2 δ ν x y).1 (axisShift2 δ ν x y).2 =
                axisShift2 δ ν (axisShift2 δ μ x y).1 (axisShift2 δ μ x y).2 := by
              unfold axisShift2; split_ifs <;> exact Prod.ext (by ring) (by ring)
            have h1 := ihl (axisShift2 δ ν x y).1 (axisShift2 δ ν x y).2
            have h2 := ihl x y
            simp only [iterDiff] at h1 h2
            rw [← h1, ← h2, hax]; ring
        exact (hg t.2.2 z₁ z₂).symm
      rw [hshift_f, hcomm_g]
    · congr 1; apply List.map_congr_left; intro t _
      simp only [Function.comp_apply]
      have hcomm_f : ∀ (l : List (Fin 2)) (x y : ℝ),
          iterDiff δ (μ :: l) f x y =
          iterDiff δ l (fun a b => f (axisShift2 δ μ a b).1 (axisShift2 δ μ a b).2 - f a b) x y := by
        intro l; induction l with
        | nil => intro x y; rfl
        | cons ν l' ihl =>
          intro x y; simp only [iterDiff]
          have hax : axisShift2 δ μ (axisShift2 δ ν x y).1 (axisShift2 δ ν x y).2 =
              axisShift2 δ ν (axisShift2 δ μ x y).1 (axisShift2 δ μ x y).2 := by
            unfold axisShift2; split_ifs <;> exact Prod.ext (by ring) (by ring)
          have h1 := ihl (axisShift2 δ ν x y).1 (axisShift2 δ ν x y).2
          have h2 := ihl x y
          simp only [iterDiff] at h1 h2
          rw [← h1, ← h2, hax]; ring
      rw [← hcomm_f]

end PCMMassGap
