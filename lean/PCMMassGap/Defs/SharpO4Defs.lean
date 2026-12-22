-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PCMMassGap.Defs.Core

/-!
# Statements from the sharp `O(4)` manuscript (`[SharpO4]`)

Definitions only. The record `SharpO4ClusterBlockInputs` states three results of `[SharpO4]` that do
not involve a target manifold:

1. Lemmas 4.1 and 4.2 for the scalar block operators `K_h, P_h, C_h, X_h, M_h, N_h`;
2. Lemma B.1, the contraction of the linear substitution on coefficient lists;
3. Lemma D.1, the product bound for a finite centered Gaussian vector.

All three are proved: Lemmas 4.1 and 4.2 in `Proofs/BlockOpsMain.lean`, Lemma B.1 in `Proofs/LinearSubstitutionProof.lean` and
Lemma D.1 in `Proofs/GaussianProductProof.lean`.

The passage from the sphere to a compact Lie group is not part of these statements.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ENNReal
open MeasureTheory ProbabilityTheory

/-- Valid fixed 1D smooth bump profile (`SharpO4 §4 p. 34`): `ContDiff ℝ (⊤ : ℕ∞)` (smooth,
NOT real-analytic!), even, nonnegative, vanishing for `|t| ≥ 1/5`, strictly positive on
`[-1/10, 1/10]`. Instantiated directly by `fun t => smoothBump1D (5 * t)` (`GroupBlockGeometry30B`). -/
structure SmoothL5Profile1D where
  φ : ℝ → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) φ
  even : ∀ t : ℝ, φ (-t) = φ t
  nonneg : ∀ t : ℝ, 0 ≤ φ t
  vanish_outside : ∀ t : ℝ, (1 / 5 : ℝ) ≤ |t| → φ t = 0
  pos_inside : ∀ t : ℝ, |t| ≤ (1 / 10 : ℝ) → 0 < φ t

/-- Block-center offset `c_L = (L - 1) / 2` in fine lattice coordinates (`SharpO4 §4 p. 34, App B`):
the center of coarse block `y ∈ ℤ²` is `(L y₁ + c_L, L y₂ + c_L)`. -/
noncomputable def blockCenterOffset (L : ℕ) : ℝ :=
  ((L : ℝ) - 1) / 2

/-- Block-centered coarse-unit `ℓ¹` distance `|(x - c_L) / L - y|₁` between a fine site `x` and
a coarse site `y` (`SharpO4 §4, (4.3), (B.5)`). -/
noncomputable def siteDistToCoarse (L : ℕ) (x y : LatticeSite) : ℝ :=
  |((x.1 : ℝ) - blockCenterOffset L) / (L : ℝ) - (y.1 : ℝ)| +
  |((x.2 : ℝ) - blockCenterOffset L) / (L : ℝ) - (y.2 : ℝ)|

/-- Unnormalized 1D block weight sampled from `prof.φ` centered in `{0, ..., L - 1}`. -/
noncomputable def blockWeight1D (prof : SmoothL5Profile1D) (L : ℕ) (r : ℕ) : ℝ :=
  prof.φ (((r : ℝ) - blockCenterOffset L) / (L : ℝ))

/-- Normalized 2D block-averaging weights `b_r` on `{0, ..., L - 1}²` derived directly from
`prof : SmoothL5Profile1D` (`SharpO4 §4 p. 34`). -/
noncomputable def blockAvgWeight (prof : SmoothL5Profile1D) (L : ℕ) (r₁ r₂ : ℕ) : ℝ :=
  (blockWeight1D prof L r₁ * blockWeight1D prof L r₂) /
    (∑ s₁ ∈ Finset.range L, ∑ s₂ ∈ Finset.range L,
      blockWeight1D prof L s₁ * blockWeight1D prof L s₂)

/-- Concrete block-averaging kernel `Q(y, x)` mapping fine site fields `u` to coarse site fields
`(Q u)(y) = ∑_{0 ≤ r₁, r₂ < L} b_r u(L y + r)` (`SharpO4 §4 p. 34`). -/
noncomputable def blockAvgKernel (prof : SmoothL5Profile1D) (L : ℕ) (y x : LatticeSite) : ℝ :=
  if (L : ℤ) * y.1 ≤ x.1 ∧ x.1 < (L : ℤ) * y.1 + (L : ℤ) ∧
     (L : ℤ) * y.2 ≤ x.2 ∧ x.2 < (L : ℤ) * y.2 + (L : ℤ) then
    blockAvgWeight prof L (Int.toNat (x.1 - (L : ℤ) * y.1)) (Int.toNat (x.2 - (L : ℤ) * y.2))
  else 0

/-- Nearest-neighbor 2D discrete Laplacian precision `K_0 = -Δ` on `ℤ²` (`SharpO4 §4.1`). -/
def discreteLaplacian2D (x y : LatticeSite) : ℝ :=
  if x = y then 4 else if |x.1 - y.1| + |x.2 - y.2| = 1 then -1 else 0

/-- Canonical positive unit lattice steps `e_0 = (1, 0)` and `e_1 = (0, 1)`. -/
def unitAxisStep : Fin 2 → LatticeSite
  | ⟨0, _⟩ => (1, 0)
  | ⟨1, _⟩ => (0, 1)

/-- Complete history-indexed scalar block-operator family `(K_h, P_h, C_h, X_h, M_h, N_h)_{h ≥ 0}`
at fixed profile `prof` and dyadic blocking factor `L` (`SharpO4 §4, Lemmas 4.1–4.2, (4.1)–(4.10)`),
with `Q = blockAvgKernel prof L`, `K 0 = discreteLaplacian2D`, uniform-in-`h` constants
`(m_op, C0, C1, C2, C_M, C_hist)`, exact `L^{-h}` history differences, all four completion
identities `(4.7)–(4.10)`, and centered affine identities `(B.6)`. -/
structure ScalarBlockOperatorFamily (prof : SmoothL5Profile1D) (L : ℕ) where
  /-- Free precision kernels `K_h : ℤ² × ℤ² → ℝ` (`K 0 = -Δ`). -/
  K : ℕ → LatticeSite → LatticeSite → ℝ
  /-- Conditional mean kernels `P_h : ℤ² × ℤ² → ℝ` (fine site `x`, coarse site `y`). -/
  P : ℕ → LatticeSite → LatticeSite → ℝ
  /-- Conditional covariance kernels `C_h = (K_h + Q* Q)⁻¹` (`a = 1`, `(4.4)`). -/
  C_ker : ℕ → LatticeSite → LatticeSite → ℝ
  /-- 4-component edge operator `X_h = A_h d` (`A_h = (√c_0 I, ℓ_h)`, `X_h* X_h = K_h`). -/
  X_ker : ℕ → (Fin 4 × LatticeSite) → LatticeSite → ℝ
  /-- Fine-output part of completion `M_h` (fine edge `(e₁, x)` from coarse edge `(e₂, y)`). -/
  M_fine : ℕ → (Fin 4 × LatticeSite) → (Fin 4 × LatticeSite) → ℝ
  /-- Coarse observation-slot part of `M_h` (coarse site `y` from coarse edge `(e₂, z)`). -/
  M_coarse : ℕ → LatticeSite → (Fin 4 × LatticeSite) → ℝ
  /-- Orthogonal complement operator `N_h` (`5`-component coarse output from coarse edge `(e₂, z)`). -/
  N_ker : ℕ → (Fin 5 × LatticeSite) → (Fin 4 × LatticeSite) → ℝ
  /-- Uniform exponential decay rate `m_op > 0` across ALL histories `h` (`(4.1)–(4.4)`). -/
  m_op : ℝ
  hm_op : 0 < m_op
  /-- Conditional covariance exponential decay rate `m_C > 0` (may depend on `L`, uniform in `h`). -/
  m_C : ℝ
  hm_C : 0 < m_C
  /-- Uniform `0, 1, 2`-th fine-difference constants for `P_h` across ALL histories `h`. -/
  C0 : ℝ
  C1 : ℝ
  C2 : ℝ
  hC0 : 0 ≤ C0
  hC1 : 0 ≤ C1
  hC2 : 0 ≤ C2
  /-- Uniform asymmetric norm constant `C_M` for `M_h, N_h, X_h, K_h` across ALL histories `h`. -/
  C_M : ℝ
  hC_M : 0 ≤ C_M
  /-- Uniform `L^{-h}` history-difference constant across ALL `h ≤ h̄`. -/
  C_hist : ℝ
  hC_hist : 0 ≤ C_hist
  /-- Conditional covariance decay constant (allowed to depend on `L`, uniform in `h`). -/
  C_cov : ℝ
  hC_cov : 0 ≤ C_cov
  /-- Depth-zero precision equals the nearest-neighbor 2D Laplacian `K_0 = -Δ` (`§4.1`). -/
  K_zero : ∀ x y : LatticeSite, K 0 x y = discreteLaplacian2D x y
  /-- Symmetry of `K_h` and `C_h`. -/
  K_symm : ∀ h x y, K h x y = K h y x
  C_symm : ∀ h x y, C_ker h x y = C_ker h y x
  /-- Exact recursive precision & conditional-mean identities (`Lemma 4.1`, `a = 1`):
  `K_h P_h = Q* K_{h+1}` and `I - Q P_h = K_{h+1}` linking consecutive histories `h, h+1`. -/
  KP_eq_Qstar_Knext : ∀ h (x y : LatticeSite),
    ∑' z : LatticeSite, K h x z * P h z y =
      ∑' w : LatticeSite, blockAvgKernel prof L w x * K (h + 1) w y
  I_sub_QP_eq_Knext : ∀ h (w y : LatticeSite),
    (if w = y then (1 : ℝ) else 0) -
      ∑' x : LatticeSite, blockAvgKernel prof L w x * P h x y = K (h + 1) w y
  /-- Exact conditional-covariance inverse identity `(K_h + Q* Q) C_h = I` (`(4.4)`, `a = 1`). -/
  KC_plus_QstarQC_eq_I : ∀ h (x y : LatticeSite),
    (∑' z : LatticeSite, K h x z * C_ker h z y) +
      (∑' z : LatticeSite,
        (∑' w : LatticeSite, blockAvgKernel prof L w x * blockAvgKernel prof L w z) *
          C_ker h z y) = if x = y then 1 else 0
  /-- Exact edge factorization `X_h* X_h = K_h` (`Lemma 4.2`). -/
  XstarX_eq_K : ∀ h (x y : LatticeSite),
    ∑' e : Fin 4 × LatticeSite, X_ker h e x * X_ker h e y = K h x y
  /-- Completion identity `(4.7)`: `M_h* M_h + N_h* N_h = I` on coarse edges. -/
  completion_4_7 : ∀ h (e₁ e₂ : Fin 4 × LatticeSite),
    (∑' f : Fin 4 × LatticeSite, M_fine h f e₁ * M_fine h f e₂) +
      (∑' w : LatticeSite, M_coarse h w e₁ * M_coarse h w e₂) +
      (∑' s : Fin 5 × LatticeSite, N_ker h s e₁ * N_ker h s e₂) =
        if e₁ = e₂ then 1 else 0
  /-- Completion identity `(4.8)`: `M_h* (X_h u, V - Q u) = X_{h+1} V` (in kernel form:
  `M_fine* X_h = M_coarse* Q` on `u`, and `M_coarse* = X_{h+1}` on `V`). -/
  completion_4_8_u : ∀ h (e : Fin 4 × LatticeSite) (x : LatticeSite),
    ∑' f : Fin 4 × LatticeSite, M_fine h f e * X_ker h f x =
      ∑' w : LatticeSite, M_coarse h w e * blockAvgKernel prof L w x
  completion_4_8_V : ∀ h (e : Fin 4 × LatticeSite) (y : LatticeSite),
    M_coarse h y e = X_ker (h + 1) e y
  /-- Completion identity `(4.9)`: `M_h X_{h+1} = (X_h P_h, I - Q P_h)`. -/
  completion_4_9_fine : ∀ h (f : Fin 4 × LatticeSite) (y : LatticeSite),
    ∑' e : Fin 4 × LatticeSite, M_fine h f e * X_ker (h + 1) e y =
      ∑' x : LatticeSite, X_ker h f x * P h x y
  completion_4_9_coarse : ∀ h (w y : LatticeSite),
    ∑' e : Fin 4 × LatticeSite, M_coarse h w e * X_ker (h + 1) e y =
      (if w = y then (1 : ℝ) else 0) -
        ∑' x : LatticeSite, blockAvgKernel prof L w x * P h x y
  /-- Completion identity `(4.10)`: `N_h X_{h+1} = 0`. -/
  completion_4_10 : ∀ h (s : Fin 5 × LatticeSite) (y : LatticeSite),
    ∑' e : Fin 4 × LatticeSite, N_ker h s e * X_ker (h + 1) e y = 0
  /-- Uniform-in-`h` weighted `0, 1, 2`-th fine-difference row bounds `C_r L^{-r}` for `P_h`
  in block-centered coarse distance `siteDistToCoarse L x y` (`Lemma 4.1 (4.3), (B.5)`). -/
  P_row_bounds : ∀ h,
    (∀ x : LatticeSite, ∀ S : Finset LatticeSite,
      ∑ y ∈ S, |P h x y| * Real.exp (m_op * siteDistToCoarse L x y) ≤ C0) ∧
    (∀ x : LatticeSite, ∀ δ ∈ ({(1, 0), (0, 1)} : Finset LatticeSite), ∀ S : Finset LatticeSite,
      ∑ y ∈ S, |P h (x.1 + δ.1, x.2 + δ.2) y - P h x y| *
        Real.exp (m_op * siteDistToCoarse L x y) ≤ C1 / (L : ℝ)) ∧
    (∀ x : LatticeSite, ∀ δ₁ ∈ ({(1, 0), (0, 1)} : Finset LatticeSite),
      ∀ δ₂ ∈ ({(1, 0), (0, 1)} : Finset LatticeSite), ∀ S : Finset LatticeSite,
      ∑ y ∈ S, |(P h (x.1 + δ₁.1 + δ₂.1, x.2 + δ₁.2 + δ₂.2) y - P h (x.1 + δ₁.1, x.2 + δ₁.2) y) -
                (P h (x.1 + δ₂.1, x.2 + δ₂.2) y - P h x y)| *
        Real.exp (m_op * siteDistToCoarse L x y) ≤ C2 / (L : ℝ) ^ 2)
  /-- Uniform-in-`h` asymmetric `M_h` bounds (`Lemma 4.2`) with EXACT fine-to-coarse centered
  distance `siteDistToCoarse L x y` on `M_fine`: row `C_M/L`, column `C_M·L`, 1st/2nd fine-diff
  rows `C_M/L²`, `C_M/L³`, and bounded coarse-to-coarse rows/columns for `M_coarse` and `N_ker`. -/
  M_asym_bounds : ∀ h,
    (∀ (e₁ : Fin 4) (x : LatticeSite), ∀ S : Finset (Fin 4 × LatticeSite),
      ∑ e₂y ∈ S, |M_fine h (e₁, x) e₂y| * Real.exp (m_op * siteDistToCoarse L x e₂y.2) ≤
        C_M / (L : ℝ)) ∧
    (∀ (e₂ : Fin 4) (y : LatticeSite), ∀ S : Finset (Fin 4 × LatticeSite),
      ∑ e₁x ∈ S, |M_fine h e₁x (e₂, y)| * Real.exp (m_op * siteDistToCoarse L e₁x.2 y) ≤
        C_M * (L : ℝ)) ∧
    (∀ (e₁ : Fin 4) (x : LatticeSite), ∀ δ ∈ ({(1, 0), (0, 1)} : Finset LatticeSite),
      ∀ S : Finset (Fin 4 × LatticeSite),
      ∑ e₂y ∈ S, |M_fine h (e₁, (x.1 + δ.1, x.2 + δ.2)) e₂y - M_fine h (e₁, x) e₂y| *
        Real.exp (m_op * siteDistToCoarse L x e₂y.2) ≤ C_M / (L : ℝ) ^ 2) ∧
    (∀ (e₁ : Fin 4) (x : LatticeSite),
      ∀ δ₁ ∈ ({(1, 0), (0, 1)} : Finset LatticeSite),
      ∀ δ₂ ∈ ({(1, 0), (0, 1)} : Finset LatticeSite),
      ∀ S : Finset (Fin 4 × LatticeSite),
      ∑ e₂y ∈ S,
        |(M_fine h (e₁, (x.1 + δ₁.1 + δ₂.1, x.2 + δ₁.2 + δ₂.2)) e₂y -
          M_fine h (e₁, (x.1 + δ₁.1, x.2 + δ₁.2)) e₂y) -
         (M_fine h (e₁, (x.1 + δ₂.1, x.2 + δ₂.2)) e₂y - M_fine h (e₁, x) e₂y)| *
        Real.exp (m_op * siteDistToCoarse L x e₂y.2) ≤ C_M / (L : ℝ) ^ 3) ∧
    (∀ (w : LatticeSite), ∀ S : Finset (Fin 4 × LatticeSite),
      ∑ ez ∈ S, |M_coarse h w ez| *
        Real.exp (m_op * ((|w.1 - ez.2.1| + |w.2 - ez.2.2| : ℤ) : ℝ)) ≤ C_M) ∧
    (∀ (ez : Fin 4 × LatticeSite), ∀ S : Finset LatticeSite,
      ∑ w ∈ S, |M_coarse h w ez| *
        Real.exp (m_op * ((|w.1 - ez.2.1| + |w.2 - ez.2.2| : ℤ) : ℝ)) ≤ C_M) ∧
    (∀ (sy : Fin 5 × LatticeSite), ∀ S : Finset (Fin 4 × LatticeSite),
      ∑ ez ∈ S, |N_ker h sy ez| *
        Real.exp (m_op * ((|sy.2.1 - ez.2.1| + |sy.2.2 - ez.2.2| : ℤ) : ℝ)) ≤ C_M)
  /-- Uniform `L^{-h}` history-difference bounds for all `h ≤ h̄` (`Lemmas 4.1–4.2`). -/
  history_diff_bounds : ∀ h hbar : ℕ, h ≤ hbar →
    (∀ x : LatticeSite, ∀ S : Finset LatticeSite,
      ∑ y ∈ S, |P hbar x y - P h x y| * Real.exp (m_op * siteDistToCoarse L x y) ≤
        C_hist * (L : ℝ) ^ (-(h : ℤ))) ∧
    (∀ x : LatticeSite, ∀ S : Finset LatticeSite,
      ∑ y ∈ S, |K hbar x y - K h x y| *
        Real.exp (m_op * ((|x.1 - y.1| + |x.2 - y.2| : ℤ) : ℝ)) ≤
        C_hist * (L : ℝ) ^ (-(h : ℤ)))
  /-- Conditional covariance exponential decay (`Lemma 4.1 (4.4)`). -/
  C_decay : ∀ h (x y : LatticeSite),
    |C_ker h x y| ≤ C_cov * Real.exp (-m_C * ((|x.1 - y.1| + |x.2 - y.2| : ℤ) : ℝ))
  /-- Exact constant preservation & block-centered affine identities `(B.6)` (`SharpO4 §4, App B`). -/
  P_constant_one : ∀ h (x : LatticeSite), ∑' y : LatticeSite, P h x y = 1
  P_affine_x : ∀ h (x : LatticeSite),
    ∑' y : LatticeSite, P h x y * ((L : ℝ) * (y.1 : ℝ) + blockCenterOffset L) = (x.1 : ℝ)
  P_affine_y : ∀ h (x : LatticeSite),
    ∑' y : LatticeSite, P h x y * ((L : ℝ) * (y.2 : ℝ) + blockCenterOffset L) = (x.2 : ℝ)
  -- The remaining fields record the rest of `[SharpO4, Lemma 4.2, pp. 36-38]`: the split
  -- `X_h = (√c₀ d, ℓ_h d)`, the depth-zero choice `ℓ_0 = √(1 - c₀) I`, and the statement that all
  -- kernels have exponential moments and the history bounds of Lemma 4.1. The operators act by
  -- convolution, so `ℓ_h` is given by its kernel on displacements.
  /-- The common constant `c₀` of `A_h = (√c₀ I, ℓ_h)`. -/
  c0 : ℝ
  hc0 : 0 < c0
  hc0_le_one : c0 ≤ 1
  /-- Convolution kernel of the edge operator `ℓ_h` (output direction `j`, input direction `k`). -/
  ell : ℕ → Fin 2 → Fin 2 → LatticeSite → ℝ
  /-- First two rows of `X_h`: `√c₀ d`. -/
  X_direct : ∀ h (k : Fin 2) (u v : LatticeSite),
    X_ker h (⟨k.1, Nat.lt_add_right 2 k.2⟩, u) v =
      Real.sqrt c0 *
        ((if v = (u.1 + (unitAxisStep k).1, u.2 + (unitAxisStep k).2) then (1 : ℝ) else 0) -
          (if v = u then (1 : ℝ) else 0))
  /-- Last two rows of `X_h`: `ℓ_h d`. -/
  X_aux : ∀ h (j : Fin 2) (u v : LatticeSite),
    X_ker h (⟨j.1 + 2, Nat.add_lt_add_right j.2 2⟩, u) v =
      ∑ k : Fin 2,
        (ell h j k (v.1 - u.1 - (unitAxisStep k).1, v.2 - u.2 - (unitAxisStep k).2) -
          ell h j k (v.1 - u.1, v.2 - u.2))
  /-- Depth zero: `ℓ_0 = √(1 - c₀) I`. -/
  ell_zero : ∀ (j k : Fin 2) (a : LatticeSite),
    ell 0 j k a = if j = k ∧ a = (0, 0) then Real.sqrt (1 - c0) else 0
  /-- Exponential moments of `ℓ_h`, uniform in `h`. -/
  ell_moment : ∀ h (j k : Fin 2) (S : Finset LatticeSite),
    ∑ a ∈ S, |ell h j k a| * Real.exp (m_op * ((|a.1| + |a.2| : ℤ) : ℝ)) ≤ C_M
  /-- History differences of `ℓ_h`. -/
  ell_history : ∀ h hbar : ℕ, h ≤ hbar → ∀ (j k : Fin 2) (S : Finset LatticeSite),
    ∑ a ∈ S, |ell hbar j k a - ell h j k a| * Real.exp (m_op * ((|a.1| + |a.2| : ℤ) : ℝ)) ≤
      C_hist * (L : ℝ) ^ (-(h : ℤ))
  /-- Exponential moments of the columns of `N_h`. -/
  N_col_moment : ∀ h (ez : Fin 4 × LatticeSite) (S : Finset (Fin 5 × LatticeSite)),
    ∑ sy ∈ S, |N_ker h sy ez| *
      Real.exp (m_op * ((|sy.2.1 - ez.2.1| + |sy.2.2 - ez.2.2| : ℤ) : ℝ)) ≤ C_M
  /-- History differences of the fine part of `M_h` (rows and columns) and of `N_h`. The coarse part
  of `M_h` is `X_{h+1}` by `(4.8)`, so its history is covered by `ell_history`. -/
  MN_history : ∀ h hbar : ℕ, h ≤ hbar →
    (∀ (e₁ : Fin 4) (x : LatticeSite) (S : Finset (Fin 4 × LatticeSite)),
      ∑ e₂y ∈ S, |M_fine hbar (e₁, x) e₂y - M_fine h (e₁, x) e₂y| *
        Real.exp (m_op * siteDistToCoarse L x e₂y.2) ≤ C_hist * (L : ℝ) ^ (-(h : ℤ))) ∧
    (∀ (e₂ : Fin 4) (y : LatticeSite) (S : Finset (Fin 4 × LatticeSite)),
      ∑ e₁x ∈ S, |M_fine hbar e₁x (e₂, y) - M_fine h e₁x (e₂, y)| *
        Real.exp (m_op * siteDistToCoarse L e₁x.2 y) ≤
          C_hist * (L : ℝ) * (L : ℝ) ^ (-(h : ℤ))) ∧
    (∀ (sy : Fin 5 × LatticeSite) (S : Finset (Fin 4 × LatticeSite)),
      ∑ ez ∈ S, |N_ker hbar sy ez - N_ker h sy ez| *
        Real.exp (m_op * ((|sy.2.1 - ez.2.1| + |sy.2.2 - ez.2.2| : ℤ) : ℝ)) ≤
          C_hist * (L : ℝ) ^ (-(h : ℤ))) ∧
    (∀ (ez : Fin 4 × LatticeSite) (S : Finset (Fin 5 × LatticeSite)),
      ∑ sy ∈ S, |N_ker hbar sy ez - N_ker h sy ez| *
        Real.exp (m_op * ((|sy.2.1 - ez.2.1| + |sy.2.2 - ez.2.2| : ℤ) : ℝ)) ≤
          C_hist * (L : ℝ) ^ (-(h : ℤ)))
  /-- `M_h` and `N_h` commute with coarse translations (they are Fourier multipliers at each coarse
  momentum, and the finite-period operators are obtained by folding these kernels, p. 38). -/
  M_translation : ∀ h (e₁ e₂ : Fin 4) (x y a : LatticeSite),
    M_fine h (e₁, (x.1 + (L : ℤ) * a.1, x.2 + (L : ℤ) * a.2)) (e₂, (y.1 + a.1, y.2 + a.2)) =
      M_fine h (e₁, x) (e₂, y)
  N_translation : ∀ h (s : Fin 5) (e : Fin 4) (w y a : LatticeSite),
    N_ker h (s, (w.1 + a.1, w.2 + a.2)) (e, (y.1 + a.1, y.2 + a.2)) = N_ker h (s, w) (e, y)

/-- Path parameter `u(r₁, ..., r_n) = 1 + ∑_i |r_i|₁` (`SharpO4 App B, (B.1)`). -/
noncomputable def pathParam {n : ℕ} (r : Fin n → LatticeSite) : ℝ :=
  1 + ∑ i : Fin n, ((|(r i).1| + |(r i).2| : ℤ) : ℝ)

/-- Exact exponential-polynomial path weight `W_σ(u) = e^{σ u} (1 + u)²` (`SharpO4 App B, (B.1)`). -/
noncomputable def pathWeight (σ u : ℝ) : ℝ :=
  Real.exp (σ * u) * (1 + u) ^ 2

/-- The 8 symmetries `D` of the square acting on `ℤ²` (`SharpO4 App B, (B.2)`). -/
def squareSym : Fin 8 → LatticeSite → LatticeSite
  | ⟨0, _⟩, p => (p.1, p.2)
  | ⟨1, _⟩, p => (-p.2, p.1)
  | ⟨2, _⟩, p => (-p.1, -p.2)
  | ⟨3, _⟩, p => (p.2, -p.1)
  | ⟨4, _⟩, p => (p.1, -p.2)
  | ⟨5, _⟩, p => (p.2, p.1)
  | ⟨6, _⟩, p => (-p.1, p.2)
  | ⟨7, _⟩, p => (-p.2, -p.1)

/-- The 4 nearest-neighbor unit steps `{±e₁, ±e₂}` in `ℤ²` (`SharpO4 App B, (B.2)`). -/
def unitSteps2D : Finset LatticeSite := {(1, 0), (-1, 0), (0, 1), (0, -1)}

/-- Anchor-subtracted linear substitution kernel `P(o + r, z) - P(o, z)` (`SharpO4 App B, (B.7)`). -/
def substKerDiff (P : LatticeSite → LatticeSite → ℝ) (o r z : LatticeSite) : ℝ :=
  P (o.1 + r.1, o.2 + r.2) z - P o z

/-- Kernel hypothesis `(B.5)` for `P` at block size `L` with constants `(c_star, K1, K2)`
(`SharpO4 App B, (B.5)`). -/
def SatisfiesAppB5 (L : ℕ) (c_star K1 K2 : ℝ) (P : LatticeSite → LatticeSite → ℝ) : Prop :=
  (∀ x : LatticeSite, ∀ δ ∈ ({(1, 0), (0, 1)} : Finset LatticeSite), ∀ S : Finset LatticeSite,
    ∑ z ∈ S, |P (x.1 + δ.1, x.2 + δ.2) z - P x z| *
      Real.exp (c_star * siteDistToCoarse L x z) ≤ K1 / (L : ℝ)) ∧
  (∀ x : LatticeSite, ∀ δ₁ ∈ ({(1, 0), (0, 1)} : Finset LatticeSite),
    ∀ δ₂ ∈ ({(1, 0), (0, 1)} : Finset LatticeSite), ∀ S : Finset LatticeSite,
    ∑ z ∈ S, |(P (x.1 + δ₁.1 + δ₂.1, x.2 + δ₁.2 + δ₂.2) z - P (x.1 + δ₁.1, x.2 + δ₁.2) z) -
              (P (x.1 + δ₂.1, x.2 + δ₂.2) z - P x z)| *
      Real.exp (c_star * siteDistToCoarse L x z) ≤ K2 / (L : ℝ) ^ 2)

/-- The three results of `[SharpO4]` used in Sections 3 and 4. All three are proved. -/
structure SharpO4ClusterBlockInputs : Prop where
  /-- **1. `[SharpO4, §4 & App A, Lemmas 4.1–4.2, (4.1)–(4.10)]` scalar block-operator family:**
  for any fixed smooth bump `prof`, there exists `L₀(prof) ≥ 16` and uniform decay/norm constants
  such that for every dyadic `L ≥ L₀(prof)` there exists a complete history-indexed
  `ScalarBlockOperatorFamily prof L` obeying `K 0 = -Δ`, `Q = blockAvgKernel prof L`,
  `(4.1)–(4.10)`, `L^{-h}` history differences, and centered affine identities `(B.6)`. -/
  sharpO4_scalar_operators :
    ∀ (prof : SmoothL5Profile1D),
      ∃ L₀ : ℕ, 16 ≤ L₀ ∧
        ∃ m_op C0 C1 C2 C_M C_hist : ℝ,
          0 < m_op ∧ 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧ 0 ≤ C_M ∧ 0 ≤ C_hist ∧
          ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧
          ∀ (L : ℕ), L₀ ≤ L → (∃ k : ℕ, L = 2 ^ k) →
            ∃ fam : ScalarBlockOperatorFamily prof L,
              fam.m_op = m_op ∧ fam.C0 = C0 ∧ fam.C1 = C1 ∧ fam.C2 = C2 ∧
              fam.C_M = C_M ∧ fam.C_hist = C_hist ∧ fam.c0 = c₀
  /-- **2. `[SharpO4, App B, Lemma B.1, (B.1)–(B.8)]` labelwise linear substitution:**
  fix `(c_star, K1, K2)` and `σ ∈ (0, c_*/2]` FIRST; THEN there exist `(L₀, C_B)` independent of
  `L`, history, and coefficients such that for every `L ≥ L₀` and every kernel `P` obeying `(B.5)`
  with `(c_star, K1, K2)`:
  - (a) for every degree `3 ≤ n ≤ 6`, substitution `(B.7)` (`y_o(o + r_i) ↦ ∑_z (P(o+r_i, z) - P(o, z)) y_O(z)`)
    obeys `‖A'_n‖_σ ≤ C_B L^{2 - n} ‖A_n‖_σ` in the exact `W_σ(u) = e^{σ u} (1 + u)²` norm; and
  - (b) for tagged compensated quadratic packets `a Q_{r,s} = a (M_{r,s} - (r · s) S_o)` (`(B.2)–(B.4)`),
    the `D`-symmetrized and output-compensated coarse packet norm obeys `‖A'_2‖_σ ≤ (C_B / L) ‖A_2‖_σ`. -/
  sharpO4_appB_linear_substitution :
    ∀ (c_star K1 K2 σ : ℝ), 0 < c_star → 0 ≤ K1 → 0 ≤ K2 → 0 < σ → σ ≤ c_star / 2 →
      ∃ (L₀ : ℕ) (C_B : ℝ), 16 ≤ L₀ ∧ 0 < C_B ∧
        ∀ (L : ℕ), L₀ ≤ L →
        ∀ (P : LatticeSite → LatticeSite → ℝ), SatisfiesAppB5 L c_star K1 K2 P →
        -- (a) Degrees `3 ≤ n ≤ 6` (`(B.8)` first bound)
        (∀ (n : ℕ), 3 ≤ n → n ≤ 6 →
          ∀ (O : LatticeSite) (S_o : Finset LatticeSite)
            (S_r : LatticeSite → Finset (Fin n → LatticeSite))
            (coeff : LatticeSite → (Fin n → LatticeSite) → ℝ) (A_norm : ℝ),
            0 ≤ A_norm →
            (∀ o ∈ S_o, (L : ℤ) * O.1 ≤ o.1 ∧ o.1 < (L : ℤ) * (O.1 + 1) ∧
              (L : ℤ) * O.2 ≤ o.2 ∧ o.2 < (L : ℤ) * (O.2 + 1)) →
            (∀ o ∈ S_o, ∑ r ∈ S_r o, |coeff o r| * pathWeight σ (pathParam r) ≤ A_norm) →
            ∀ (S_z : Finset (Fin n → LatticeSite)),
              ∑ z ∈ S_z,
                |∑ o ∈ S_o, ∑ r ∈ S_r o, coeff o r *
                  ∏ i : Fin n, substKerDiff P o (r i) (z i)| *
                  pathWeight σ (pathParam (fun i => ((z i).1 - O.1, (z i).2 - O.2))) ≤
                C_B * (L : ℝ) ^ ((2 : ℤ) - (n : ℤ)) * A_norm) ∧
        -- (b) Degree `2` tagged compensated quadratic packets `(B.2)–(B.4)` (`(B.8)` second bound)
        (∀ (O : LatticeSite) (S_o : Finset LatticeSite)
          (S_rs : LatticeSite → Finset (LatticeSite × LatticeSite))
          (coeff : LatticeSite → LatticeSite × LatticeSite → ℝ) (A2_norm : ℝ),
          0 ≤ A2_norm →
          (∀ o ∈ S_o, (L : ℤ) * O.1 ≤ o.1 ∧ o.1 < (L : ℤ) * (O.1 + 1) ∧
            (L : ℤ) * O.2 ≤ o.2 ∧ o.2 < (L : ℤ) * (O.2 + 1)) →
          (∀ o ∈ S_o, ∑ rs ∈ S_rs o,
            |coeff o rs| *
              (pathWeight σ (1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ)) +
               (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) * pathWeight σ 3) ≤ A2_norm) →
          ∀ (S_z : Finset (LatticeSite × LatticeSite)),
            ∑ zz ∈ S_z,
              |∑ o ∈ S_o, ∑ rs ∈ S_rs o, coeff o rs *
                ((1 / 8 : ℝ) * ∑ g : Fin 8,
                    substKerDiff P o (squareSym g rs.1) zz.1 *
                    substKerDiff P o (squareSym g rs.2) zz.2 -
                  ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) *
                    (1 / 4 : ℝ) * ∑ e ∈ unitSteps2D,
                      substKerDiff P o e zz.1 * substKerDiff P o e zz.2)| *
                (pathWeight σ (1 + ((|zz.1.1 - O.1| + |zz.1.2 - O.2| +
                    |zz.2.1 - O.1| + |zz.2.2 - O.2| : ℤ) : ℝ)) +
                 (|((zz.1.1 - O.1) * (zz.2.1 - O.1) +
                    (zz.1.2 - O.2) * (zz.2.2 - O.2) : ℤ)| : ℝ) * pathWeight σ 3) ≤
              (C_B / (L : ℝ)) * A2_norm)
  /-- **3. `[SharpO4, App D, Lemma D.1]` finite-dimensional centered Gaussian product:**
  arbitrary finite scalar dimension `N`, genuine centered joint Gaussian `X` (`HasLaw` to
  `gaussianReal 0 v_v` with `0 ≤ v_v ≤ c_* ‖v‖²`), measurable factors, explicit
  `Integrable (fun ω => (score ω) ^ 4) P`, explicit event probability `P(E) ≤ exp(-τ n)`
  (with `E = Set.univ` at `n = 0`), full `(D.1)–(D.2)` hypotheses, and the EXACT direct ratio
  envelope `|R_fac α ω| ≤ √(e_α) exp(2 √(e_α) (1 + ∑_{i ∈ I_α} X_i²))` (`SharpO4.txt:5396`),
  yielding `|E[ord · fail · score · ∏ R_α]| ≤ M_ord · M_score · exp(-τ n / 2) · ∏ e_α^{1/4}`. -/
  sharpO4_appD_gaussian_product :
    ∀ (N : ℕ) (c_star : ℝ), 0 < c_star →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → (Fin N → ℝ)),
      -- Genuine centered joint Gaussian with `0 ≤ Cov ≤ c_* I`
      (∀ v : Fin N → ℝ, ∃ σsq : NNReal, (σsq : ℝ) ≤ c_star * ∑ i : Fin N, (v i) ^ 2 ∧
        HasLaw (fun ω => ∑ i, v i * X ω i) (gaussianReal 0 σsq) P) →
      ∀ (ιR : Type) [Fintype ιR]
        (I_supp : ιR → Finset (Fin N)) (e_α : ιR → ℝ)
        (R_fac : ιR → Ω → ℝ) (ord_prod fail_prod score : Ω → ℝ)
        (E_fail : Set Ω) (τ : ℝ) (n_fail : ℕ) (M_ord M_score : ℝ),
        (∀ α, 0 < e_α α ∧ e_α α ≤ 1) →
        (∀ i : Fin N, ∑ α ∈ Finset.univ.filter (fun α => i ∈ I_supp α), Real.sqrt (e_α α) ≤
          1 / (64 * c_star)) →
        (∀ α : ιR, (2 + 4 * c_star * ((I_supp α).card : ℝ)) * Real.sqrt (e_α α) ≤
          (1 / 4 : ℝ) * Real.log (1 / e_α α)) →
        MeasurableSet E_fail →
        (n_fail = 0 → E_fail = Set.univ) →
        0 ≤ τ →
        (P E_fail).toReal ≤ Real.exp (-τ * (n_fail : ℝ)) →
        Measurable ord_prod →
        Measurable fail_prod →
        Measurable score →
        (∀ α, Measurable (R_fac α)) →
        (∀ ω, (ω ∈ E_fail → |fail_prod ω| ≤ 1) ∧ (ω ∉ E_fail → fail_prod ω = 0)) →
        0 ≤ M_ord → 0 ≤ M_score →
        (∀ ω, |ord_prod ω| ≤ M_ord) →
        Integrable (fun ω => (score ω) ^ 4) P →
        (∫ ω, (score ω) ^ 4 ∂P) ^ (1 / 4 : ℝ) ≤ M_score →
        (∀ α ω, |R_fac α ω| ≤ Real.sqrt (e_α α) *
          Real.exp (2 * Real.sqrt (e_α α) * (1 + ∑ i ∈ I_supp α, (X ω i) ^ 2))) →
        Integrable (fun ω => ord_prod ω * fail_prod ω * score ω * ∏ α : ιR, R_fac α ω) P →
        |∫ ω, (ord_prod ω * fail_prod ω * score ω * ∏ α : ιR, R_fac α ω) ∂P| ≤
          M_ord * M_score * Real.exp (-(τ * (n_fail : ℝ)) / 2) *
            ∏ α : ιR, (e_α α) ^ (1 / 4 : ℝ)

end PCMMassGap
