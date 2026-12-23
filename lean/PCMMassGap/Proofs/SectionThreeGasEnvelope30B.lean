-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvVertex30B
public import PCMMassGap.Proofs.SectionThreeGasEnvOld30B
public import PCMMassGap.Proofs.SectionThreeGasEnvGauss30B
public import PCMMassGap.Proofs.SectionThreeGasEnvDefault30B
import Mathlib

/-!
# Section 3, the gas of one step: envelopes of the single letters

`v1.tex` lines 1067-1110, `[SharpO4, (5.18)-(5.25), Appendix D.1]`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

/-- **G3a. Envelopes.** Every free letter is at most half its envelope `maj` times a Gaussian growth
`exp(growth * ∑ |Z|²)`, for every pattern of seeds, at the cutoffs `t'` and `4 t'`. For the empty pattern the
letter is eight times differentiable along every finite number of directions, and the same bound holds, up to
the factor `B⁸`, for all derivatives through order eight along directions that move the
output spins of its support by at most `t' B` and the Gaussian field by at most `p B`.

Proved from one lemma for each class of letters: `env_vertex`, `env_old`, `env_gauss`, `env_default`.

The factor `1/2` pays for the Gaussian mean of the growth factors of a family, which is at most
`exp(C_L R⁻²)` for each letter. There is room for it, since `maj` has a spare power of `H`, `R` or `exp(p)`.

The failure of a default is written in Chebyshev form: a failed test forces `|Z| ≥ c p` at a site of the
stencil, so its indicator is at most `exp(-2 p) exp(R⁻⁴ ∑ |Z|²)`.

TeX: 1023-1066 (window estimates), 1067-1078 (orders), 1099-1110 (chains). O4: (5.18)-(5.25), Appendix D.1.
Existing tools: `combes_thomas_resolvent_decay`, `principal_window_inv_residual_vanishes`,
`holeWindowSymmTensorPrec_props`, `block_mean_quadratic_normal_bound`,
`appD_weighted_eighth_path_sum_small`, `C8Bound.prod`.
Uses from O4 Lemma 4.2: `X_direct`, `X_aux`, `ell_moment`, `N_col_moment`, `M_translation`,
`N_translation`. -/
theorem letter_envelope (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      ∀ α : Atom m 𝒟.L, ¬α.IsCov → (∀ s, α ≠ .seed s) →
      (∀ τ : ℝ, τ = 𝒟.t' ∨ τ = 4 * 𝒟.t' → ∀ (Pt : Finset (Seed m 𝒟.L)), 𝒟.Free m Pt α →
        ∀ V : TorusConfig M m, (∀ e : TorusBond m, bondEnd1 e ∈ 𝒟.supp m α → bondEnd2 e ∈ 𝒟.supp m α →
          (.inr (.inr e) : Seed m 𝒟.L) ∉ Pt → torusBondChord M m V e ≤ τ) →
        ∀ u tag Z, |𝒟.atomVal m τ Pt V u tag Z α| ≤
          𝒟.maj m α / 2 * Real.exp (𝒟.growth m α * 𝒟.fieldSq m α Z)) ∧
      ∀ (B : ℝ), 1 ≤ B → ∀ (r : ℕ)
        (v : Fin r → TorusSite m → Fin M.dim → ℝ) (z : Fin r → GasData.Field M m 𝒟.L),
        (∀ i, ∀ Y ∈ 𝒟.supp m α, ∑ a, v i Y a ^ 2 ≤ (𝒟.t' * B) ^ 2) →
        (∀ i x, blockOfFine m 𝒟.L x ∈ 𝒟.supp m α → ∑ a, z i (x, a) ^ 2 ≤ (𝒟.p * B) ^ 2) →
        ∀ V : TorusConfig M m, SmallOnTorus M m (4 * 𝒟.t') (𝒟.supp m α) V → ∀ u tag Z,
          ContDiffAt ℝ 8 (fun θ : Fin r → ℝ =>
            𝒟.atomVal m (4 * 𝒟.t') ∅ (moveCfg M 𝒟.T v θ V) u tag (Z + ∑ i, θ i • z i) α) 0 ∧
          (r ≤ 8 → |iteratedFDeriv ℝ r (fun θ : Fin r → ℝ =>
            𝒟.atomVal m (4 * 𝒟.t') ∅ (moveCfg M 𝒟.T v θ V) u tag (Z + ∑ i, θ i • z i) α) 0
              (fun i => Pi.single i 1)| ≤
            B ^ 8 * (𝒟.maj m α / 2) * Real.exp (𝒟.growth m α * 𝒟.fieldSq m α Z)) := by
  refine (((env_vertex M hM T hT ch K hd0 hd0_lt hσ).and (env_old M hM T hT ch K hd0 hd0_lt hσ)).and
    ((env_gauss M hM T hT ch K hd0 hd0_lt hσ).and (env_default M hM T hT ch K hd0 hd0_lt hσ))).mono ?_
  rintro 𝒟 ⟨⟨h1, h2⟩, h3, h4⟩ m _ hm α hcov hseed
  obtain ⟨hvac, hdefect⟩ := h1 m hm
  obtain ⟨hin, hout, htheta, hbulk, hwind⟩ := h2 m hm
  obtain ⟨hlin, hquad, hdet⟩ := h3 m hm
  obtain ⟨hedge, hnoise, hchart⟩ := h4 m hm
  cases α with
  | seed s => exact absurd rfl (hseed s)
  | vac i => exact hvac i
  | defect E => exact hdefect E
  | inTail f J far => exact hin f J far
  | outTail E J far => exact hout E J far
  | theta x => exact htheta x
  | oldB x X s => exact hbulk x X s
  | oldW x X => exact hwind x X
  | lin x => exact hlin x
  | quad J => exact hquad J
  | det J => exact hdet J
  | edge e => exact hedge e
  | noise Y => exact hnoise Y
  | chart x => exact hchart x
  | covB x X D s g => exact absurd trivial hcov
  | covW X D => exact absurd trivial hcov

end PCMMassGap
