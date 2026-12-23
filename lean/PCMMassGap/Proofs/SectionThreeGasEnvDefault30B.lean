-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSpins30B
public import PCMMassGap.Proofs.SectionThreeGasStat30B
public import PCMMassGap.Proofs.SectionThreeProjSmooth30B
public import PCMMassGap.Proofs.SectionThreeGasEnvDefaultEdge30B
public import PCMMassGap.Proofs.SectionThreeGasEnvDefaultNoise30B
public import PCMMassGap.Proofs.SectionThreeGasEnvDefaultChart30B
import Mathlib

/-!
# Section 3, the gas of one step: envelopes of the opened defaults

`v1.tex` lines 1041-1066. One class of letters of `letter_envelope`. The parts:

* `SectionThreeGasEnvDefaultNums30B`: scales, and the payment of all losses by the Gaussian growth.
* `SectionThreeGasEnvDefaultCalc30B`: eight derivatives of smooth step functions of moved spins.
* `SectionThreeGasEnvDefaultAlg30B`, `SectionThreeGasEnvDefaultRows30B`: small rows give small predicted chords.
* `SectionThreeGasEnvDefaultPred30B`: the predicted chord is at most `t / 8`, the predicted block mean is at most
  `C t` away from the block spin.
* `SectionThreeGasEnvDefaultLetter30B`: a failed test forces a large field.
* `SectionThreeGasEnvDefaultEdge30B`, `SectionThreeGasEnvDefaultNoise30B`, `SectionThreeGasEnvDefaultChart30B`: the
  three classes.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical

/-- **Opened defaults.** The value vanishes unless the test fails. The predicted fine chords are at most
`C t' / L` with `C` independent of `L`, and the predicted block means are deep inside the tube: by `stat_size` the
rows at the prediction are of second order, so `√c₀ dq` is the row of `M_h X_{h+1} V` up to `R^20 t²`, and that row
is at most `C t' / L`. So a failed test
forces `|Z| ≥ c p` at a site of the stencil, and its indicator is at most `exp(-2 p) exp(R⁻⁴ ∑ |Z|²)`. A free
default is farther than `14 R` from the seeds. Derivatives cost powers of `R` and of `1 / δ`, paid by a small
part of `exp(-c p²)`. The nearest point is smooth by `proj_smooth`.

TeX: 1041-1066. O4: (5.16), (5.27), Appendix D.1. -/
theorem env_default (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      (∀ e, 𝒟.LetterBound m (.edge e)) ∧ (∀ Y, 𝒟.LetterBound m (.noise Y)) ∧
      ∀ x, 𝒟.LetterBound m (.chart x) := by
  refine ((envd_letter_edge M hM T hT ch K hd0 hd0_lt hσ).and ((envd_letter_noise M hM T hT ch K hd0 hd0_lt hσ).and
    (envd_letter_chart M hM T hT ch K hd0 hd0_lt hσ))).mono ?_
  rintro 𝒟 ⟨h1, h2, h3⟩ m _ hm
  exact ⟨h1 m hm, h2 m hm, h3 m hm⟩

end PCMMassGap
