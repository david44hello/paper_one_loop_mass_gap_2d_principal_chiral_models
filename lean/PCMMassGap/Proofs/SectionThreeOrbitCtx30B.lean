-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitPlaneCoef30B
import Mathlib

/-!
# Section 3, the canonical orbit: the data of a step

`exists_torCtx_proof`: the block step has the data `TorCtx` for one rate `τ` that depends on the constants `K` only.
The rate is `ε / 16` with the rate `ε` of `torusC_decay_uniform`. The factor `1 / 2` is lost in the
geometric mean for the difference of two depths (`C_pair_le`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-- The history condition holds for large `L`, with a bound that depends on `K` only. -/
lemma nct_hist (K : O4Consts) : ∃ L₀ : ℕ, 16 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
    ∀ fam : ScalarBlockOperatorFamily smoothL5Profile1D L, K.For fam →
      fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350 := by
  have hm2 : 0 < K.m_op ^ 2 := pow_pos K.m_op_pos 2
  obtain ⟨n, hn⟩ := exists_nat_ge (1350 * K.C_hist / K.m_op ^ 2)
  refine ⟨max 16 n, le_max_left _ _, fun L hL fam hfam => ?_⟩
  obtain ⟨h1, _, _, _, _, h2, _⟩ := hfam
  have hL0 : (0 : ℝ) < L := by
    have : 0 < L := lt_of_lt_of_le (by norm_num) ((le_max_left 16 n).trans hL)
    exact_mod_cast this
  have h3 : (n : ℝ) ≤ L := by exact_mod_cast (le_max_right 16 n).trans hL
  have h4 := (div_le_iff₀ hm2).mp (hn.trans h3)
  rw [h1, h2, div_le_div_iff₀ (mul_pos hm2 hL0) (by norm_num)]
  linarith

/-- The weights of the group observation are the bump weights. -/
lemma nct_wt (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) (L : ℕ) (hL : 6 ≤ L) (δ : ℝ) (hδ : 0 < δ)
    (hδ_le : δ ≤ generalTubeMaxRadius M hM / 2) (p : Fin L × Fin L) :
    (groupSpec M hM L hL δ hδ hδ_le).b_wt p = smoothL5BumpWeight L p := rfl

/-- The projection of the block mean is measurable. -/
lemma nct_proj (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) (L : ℕ) (hL : 6 ≤ L) (δ : ℝ) (hδ : 0 < δ)
    (hδ_le : δ ≤ generalTubeMaxRadius M hM / 2) :
    Measurable fun cfg : (Fin L × Fin L) → M.G =>
      (groupSpec M hM L hL δ hδ hδ_le).proj (blockMatrixMean M (groupSpec M hM L hL δ hδ hδ_le) cfg) :=
  smoothL5GroupObsSpec_proj_meas M hM L hL δ hδ (hδ_le.trans (by linarith [generalTubeMaxRadius_pos M hM]))

/-- **The data of a step.** The rate `τ` depends on the constants `K` only. -/
theorem exists_torCtx_proof (K : O4Consts) : ∃ τ : ℝ, 0 < τ ∧ 7 * τ ≤ K.m_op ∧ ∃ L₀ : ℕ, 16 ≤ L₀ ∧
    ∀ (L : ℕ) (hL : 6 ≤ L) [NeZero L], L₀ ≤ L → ∀ fam : ScalarBlockOperatorFamily smoothL5Profile1D L, K.For fam →
    ∀ (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      IsLieFrame M T → ∀ (δ : ℝ) (hδ : 0 < δ) (hδ_le : δ ≤ generalTubeMaxRadius M hM / 2),
        TorCtx M T L fam (groupSpec M hM L hL δ hδ hδ_le) τ := by
  obtain ⟨ε, hε, _, hεm, hdec⟩ := torusC_decay_uniform K
  obtain ⟨L₀, hL₀, hhist⟩ := nct_hist K
  have hm := K.m_op_pos
  refine ⟨ε / 16, by positivity, by linarith, L₀, hL₀, fun L hL _ hLL fam hfam M hM T hT δ hδ hδ_le => ?_⟩
  have hh := hhist L hLL fam hfam
  have htor := hdec hL fam hfam hh
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have hS : 1 ≤ covSize L := by unfold covSize; nlinarith
  obtain ⟨K', hK', hpair⟩ := C_pair_le (fam := fam) hL (zero_le_one.trans hS) (planeC_decay hL fam htor) hε.le
  exact
    { frame := hT
      six := hL
      wt := nct_wt M hM L hL δ hδ hδ_le
      τ_pos := by positivity
      τ_op := by rw [hfam.1]; linarith
      cov := ⟨K', hK', fun h A hA hAh x y => by
        rw [show 8 * (ε / 16) = ε / 2 by ring]; exact hpair h A hA hAh x y⟩
      hhist := hh
      proj := nct_proj M hM L hL δ hδ hδ_le
      tor := ⟨covSize L, hS, fun h m _ x y => by
        refine (htor h m x y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (zero_le_one.trans hS))
        have hd : 0 ≤ torusL1Dist (m * L) x y / L := div_nonneg (torusL1Dist_nonneg _ x y) (Nat.cast_nonneg _)
        nlinarith [mul_nonneg hε.le hd]⟩ }

end PCMMassGap
