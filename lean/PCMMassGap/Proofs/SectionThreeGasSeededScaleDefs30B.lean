-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvelope30B
public import PCMMassGap.Proofs.SectionThreeGasVac30B
public import PCMMassGap.Proofs.SectionThreeGasNums30B
public import PCMMassGap.Proofs.SectionThreeGasSeededJet30B
public import PCMMassGap.Proofs.SectionThreeReserveScale30B
public import PCMMassGap.Proofs.SectionThreeReserveCtx30B
import Mathlib

/-!
# Section 3, families with seeds: scales

* `SeeReg`: the facts about the scales that all parts use. Every length is a power of `ell = log H`, the number `p` is
  larger than `ell ^ 100`, and `exp p` is larger than every power of `H`.
* `see_const`: a number that is chosen before `H'` is at most `log H`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory ProbabilityTheory Classical Filter

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ)

/-- The number `log H`. -/
noncomputable def ell : ℝ := Real.log 𝒟.H

end GasData

/-- The scales of one step, for large `H'`. -/
structure SeeReg {M : PCMGroupRep} {σ : ℝ} (K : O4Consts) (𝒟 : GasData M σ) : Prop where
  frame : IsLieFrame M 𝒟.T
  L_ge : 1000 ≤ 𝒟.L
  consts : K.For 𝒟.fam
  rates : SectionFourRates 𝒟.fam
  norms : 𝒟.N.For 𝒟.T 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H 𝒟.S
  state : InClass 𝒟.T 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H 𝒟.S
  weights : ∀ p, 𝒟.spec.b_wt p = smoothL5BumpWeight 𝒟.L p
  proj_meas : Measurable fun cfg : (Fin 𝒟.L × Fin 𝒟.L) → M.G => 𝒟.spec.proj (blockMatrixMean M 𝒟.spec cfg)
  lists : 𝒟.lists.CapLe 𝒟.ell
  b_lo : 𝒟.H / 2 ≤ 𝒟.b
  b_hi : 𝒟.b ≤ 2 * 𝒟.H
  W_ge : 1 ≤ 𝒟.W
  W_le : 𝒟.W ≤ 𝒟.ell
  L_le : (𝒟.L : ℝ) ≤ 𝒟.ell
  ell_ge : 100 ≤ 𝒟.ell
  ell_big : 10 ^ 6 ≤ 𝒟.ell
  H_eq : 𝒟.H = Real.exp 𝒟.ell
  R_lo : 𝒟.ell ^ 2 ≤ 𝒟.R
  R_hi : (𝒟.R : ℝ) ≤ 2 * 𝒟.ell ^ 2
  R'_lo : (𝒟.R : ℝ) ≤ 2 * 𝒟.R'
  R'_hi : 𝒟.R' ≤ 𝒟.R
  p_lo : 𝒟.ell ^ 100 ≤ 𝒟.p
  p_hi : 𝒟.p ^ 100 ≤ Real.exp (𝒟.ell / 100)
  t_eq : 𝒟.t = Real.exp (-(𝒟.ell / 2)) * 𝒟.p
  t_le : 𝒟.t ≤ 2 * 𝒟.t'
  t'_le : 𝒟.t' ≤ 2 * 𝒟.t
  period : ∀ m : ℕ, 𝒟.Period m → 1000 * 𝒟.R' ≤ m
  chart_rad : 𝒟.chart.r₀⁻¹ ≤ 𝒟.ell
  /-- The fine torus of a period is a period of the input level. -/
  level : ∀ (m : ℕ) [NeZero m], 𝒟.Period m → LevelPeriod M 𝒟.L 𝒟.Cadm 𝒟.H (m * 𝒟.L)

section Regime

variable {M : PCMGroupRep} {hM : IsSimpleNonAbelianModel M}
  {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {ch : LieChart M T} {K : O4Consts}
  {d0 σ : ℝ}

/-- A number that depends only on the data chosen before `H'` is at most `log H`. -/
lemma see_const (F : GasData M σ → ℝ)
    (hF : ∀ (𝒟 : GasData M σ) (H₁ : ℝ) (h₁ : ℕ) (l₁ : CanonLists M σ) (b₁ : ℝ) (S₁ : ClassState M) (N₁ : ClassNorms M),
      F { 𝒟 with H' := H₁, h := h₁, lists := l₁, b := b₁, S := S₁, N := N₁ } = F 𝒟) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => F 𝒟 ≤ 𝒟.ell := by
  refine ⟨1, 0, one_pos, fun W D _ _ δ hδ hδ_le => ⟨16, le_rfl, fun L hL neL _ _ fam _ _ B => ?_⟩⟩
  refine ⟨0, 0, fun Cadm P _ _ => ?_⟩
  let 𝒟₀ : GasData M σ :=
    { T := T, chart := ch, W := W, D := D, L := L, neL := neL, fam := fam,
      spec := groupSpec M hM L hL δ hδ hδ_le, d0 := d0, Cadm := Cadm, P := P, H' := 0, h := 0,
      lists := CanonLists.zero M σ, b := 0, S := ClassState.zero M,
      N := ⟨fun _ => 0, fun _ _ _ => 0, fun _ => 0, fun _ _ => 0⟩ }
  have hlog : Tendsto (fun H' : ℝ => Real.log (H' + blockGamma M L)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.1 (hlog.eventually (eventually_ge_atTop (F 𝒟₀)))
  refine ⟨H₀, fun H' hH' h lists _ _ b _ _ S _ N _ => ?_⟩
  have h1 := hF 𝒟₀ H' h lists b S N
  exact (le_of_eq h1).trans (hH₀ H' hH')

end Regime

end PCMMassGap
