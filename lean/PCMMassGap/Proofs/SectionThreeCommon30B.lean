-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeStep30B
public import PCMMassGap.Proofs.SectionFourClose30B
import Mathlib

/-!
# Section 3: constants and the canonical orbit

* `O4Consts`: the constants of `[SharpO4, Lemmas 4.1, 4.2]`. They are fixed before `L`.
* `groupSpec`: the group observation of `v1.tex` lines 840-859 used in every statement.
* `CanonOrbit`: the seven lists at every depth, with the coefficients `α_h`, `κ_h`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-- The constants of the scalar block operators, chosen before the block size. -/
structure O4Consts where
  m_op : ℝ
  C0 : ℝ
  C1 : ℝ
  C2 : ℝ
  C_M : ℝ
  C_hist : ℝ
  c0 : ℝ
  m_op_pos : 0 < m_op
  C0_nonneg : 0 ≤ C0
  C1_nonneg : 0 ≤ C1
  C2_nonneg : 0 ≤ C2
  C_M_nonneg : 0 ≤ C_M
  C_hist_nonneg : 0 ≤ C_hist
  c0_pos : 0 < c0
  c0_le_one : c0 ≤ 1

/-- The family has the constants `K`. -/
def O4Consts.For (K : O4Consts) {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) : Prop :=
  fam.m_op = K.m_op ∧ fam.C0 = K.C0 ∧ fam.C1 = K.C1 ∧ fam.C2 = K.C2 ∧ fam.C_M = K.C_M ∧
    fam.C_hist = K.C_hist ∧ fam.c0 = K.c0

/-- Lemmas 4.1 and 4.2 of `[SharpO4]` give one set of constants and a family with these constants at every large dyadic
`L`. -/
lemma exists_o4Consts (S4 : SharpO4ClusterBlockInputs) :
    ∃ (K : O4Consts) (L₀ : ℕ), 16 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → (∃ k : ℕ, L = 2 ^ k) →
      ∃ fam : ScalarBlockOperatorFamily smoothL5Profile1D L, K.For fam := by
  obtain ⟨L₀, hL₀, m_op, C0, C1, C2, C_M, C_hist, h1, h2, h3, h4, h5, h6, c₀, h7, h8, hfam⟩ :=
    S4.sharpO4_scalar_operators smoothL5Profile1D
  exact ⟨⟨m_op, C0, C1, C2, C_M, C_hist, c₀, h1, h2, h3, h4, h5, h6, h7, h8⟩, L₀, hL₀,
    fun L hL hk => hfam L hL hk⟩

/-- The group observation with bump weights and tube radius `δ`. The radius is at most half of the
radius on which the nearest-point projection is known to be regular. -/
noncomputable def groupSpec (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) (L : ℕ) (hL : 6 ≤ L)
    (δ : ℝ) (hδ : 0 < δ) (hδ_le : δ ≤ generalTubeMaxRadius M hM / 2) : GroupObsSpec M L :=
  smoothL5GroupObsSpec M hM L hL δ hδ
    (hδ_le.trans (by linarith [generalTubeMaxRadius_pos M hM]))

/-- The canonical orbit of Proposition 3.1: the seven lists at each depth, starting from zero, bounded by
one number, with coefficients `α_h = sectionFourAlpha` and `κ_h`, and with the canonical step relation
between consecutive depths. -/
structure CanonOrbit {M : PCMGroupRep} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L : ℕ} (hL : 6 ≤ L) [NeZero L] (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (spec : GroupObsSpec M L) (σ : ℝ) where
  lists : ℕ → CanonLists M σ
  kappa : ℕ → ℝ
  B : ℝ
  kappa_lim : ℝ
  rho : ℝ
  lists_zero : lists 0 = CanonLists.zero M σ
  B_nonneg : 0 ≤ B
  lists_cap : ∀ h, (lists h).CapLe B
  lists_inv : ∀ h, (lists h).IsInvariant T
  rho_nonneg : 0 ≤ rho
  rho_lt_one : rho < 1
  kappa_bound : ∀ h, |kappa h| ≤ B
  kappa_conv : ∀ h, |kappa h - kappa_lim| ≤ B * rho ^ h
  step : ∀ h, (fullModel T fam spec h (lists h)).IsCanonicalStep (lists (h + 1))
    (sectionFourAlpha M T hL fam h) (kappa h)

/-- The coupling after the canonical part of a step, `b + α_h + κ_h / b`. -/
noncomputable def CanonOrbit.nextB {M : PCMGroupRep}
    {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} {hL : 6 ≤ L} [NeZero L]
    {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {σ : ℝ}
    (orb : CanonOrbit T hL fam spec σ) (h : ℕ) (b : ℝ) : ℝ :=
  b + sectionFourAlpha M T hL fam h + orb.kappa h / b

/-- The smooth lists of a class density summed over the anchors of the torus, with their masks. -/
noncomputable def listsSum {M : PCMGroupRep}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {σ : ℝ} (lists : CanonLists M σ)
    (P H b : ℝ) (n : ℕ) [NeZero n] (V : TorusConfig M n) : ℝ :=
  ∑ o : TorusSite n, listsAt T lists b
    (ballMask M (terminalCutoff P H) (levelRad H) (anchoredCfg V o)) (anchoredCfg V o)

end PCMMassGap
