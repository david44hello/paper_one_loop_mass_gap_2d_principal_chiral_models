-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeCommon30B
public import PCMMassGap.Proofs.SectionThreeCoverAbsorb30B
public import PCMMassGap.Proofs.SectionThreeCoverRaw30B
import Mathlib

/-!
# Section 3, the cover: connected sums and exact reassembly

`v1.tex` lines 1132-1165, `[SharpO4, Section 5.4]`. The two theorems are pure polymer combinatorics: no
kernel, no list and no density enters.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-- A cover absorbs corrections. A correction is nonzero only if its support contains a bad bond.
It then meets the label of the cover that carries this bond. Opening `exp(-C) = 1 + (exp(-C) - 1)` for
each correction and joining the letters to the labels they meet gives a cover again. The load of a joined
label is the sum of the loads (union of the records). The spare factor `4` in the support exponent pays for
the number of ways to join.

TeX: 1156-1165. O4: Section 5.4 after (5.30). Existing tools: `mandatory_cover_partition_sum_factorization`,
`removal_exponential_expansion_preserves_cover`, `exact_mobius_mandatory_cover_reassembly`,
`stage1_seeded_to_stage2_site_hit_le`, `removal_exp_abs_majorant_le`, `connected_subset_weight_sum_le`. -/
theorem cover_absorb (M : PCMGroupRep) (L : ℕ) (hL : 2 ≤ L) {A : ℝ} (hA : 1 ≤ A) :
    ∃ Cadm₀ P₀ : ℝ, ∀ Cadm P : ℝ, Cadm₀ ≤ Cadm → P₀ ≤ P → ∃ H₀ : ℝ, ∀ H' : ℝ, H₀ ≤ H' →
      ∀ (G : CovFamily M) (C : ErrFamily M) (w η : ℝ),
        0 ≤ w → w * (levelRad H' : ℝ) ^ 8 ≤ 1 → 0 ≤ η → η * (levelRad H' : ℝ) ^ 8 ≤ 1 →
        G.Reg L Cadm H' (4 * A) w → C.IsCorrection L Cadm P H' (4 * A) η →
        ∃ G' : CovFamily M, G'.Reg L Cadm H' A (4 * w) ∧
          ∀ (m : ℕ) [NeZero m], LevelPeriod M L Cadm H' m → ∀ V : TorusConfig M m,
            mandatorySum (G.torusWeight (levelRad H') m V) (badBonds M m (terminalCutoff P H') V) *
                Real.exp (-C.bareSum (levelRad H') m V) =
              mandatorySum (G'.torusWeight (levelRad H') m V)
                (badBonds M m (terminalCutoff P H') V) := by
  obtain ⟨H₀, -, hH₀⟩ := exists_levelRad_ge 100
  exact ⟨0, 0, fun Cadm P _ _ => ⟨H₀, fun H' hH' G C w η hw hwR hη hηR hG hC =>
    cover_absorb_of_large (by linarith) (by linarith) (hH₀ H' hH') hw hwR hη hηR hG hC⟩⟩

/-- Exact reassembly. Given a gas of small regular polymers `Kv + Fr` and polymers `Gs` with bad
bonds, and given the logarithm of the gas of `Kv` alone, the whole gas is a regular exponential times a
mandatory cover. The function `act` stands for the kinetic shift and the new lists. It is arbitrary.

The new errors `F₂` contain `F`, the first-order part of `Fr`, and all connected sums with at least one
factor `Fr`. Their supports are invariant under the square group: labels of one orbit are added, and the
change of the masks goes to the cover. The norm of `F₂` is at most `ε₁` times the cap, if the norms of `F`
and `Fr` are at most `ε₂` times the cap.

TeX: 1132-1165. O4: (5.29), (5.30) and the text around them; the orbits are treated on p. 41.
Existing tools: `kotecky_preiss_finite_empty_bg` through `torus_kp_empty_bg_cluster_expansion`,
`torus_mandatory_cover_full_reassembly`, `torus_kp_zero_weight_root_removal_bound`,
`kp_from_support_overlap`, `prepared_factor_opening_component_bijection`, `cover_absorb`. -/
theorem raw_step (G_kp : KoteckyPreissFacts) (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T)
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ ε₂ : ℝ, 0 < ε₂ ∧ ∀ L : ℕ, 2 ≤ L →
      ∃ Cadm₀ P₀ : ℝ, ∀ Cadm P : ℝ, Cadm₀ ≤ Cadm → P₀ ≤ P → ∃ H₀ : ℝ, ∀ H' : ℝ, H₀ ≤ H' →
      ∀ (Kv Fr F C : ErrFamily M) (Gs : CovFamily M),
        Kv.Reg T L Cadm P H' gasExponent (H' ^ (-(2 / 5 : ℝ))) →
        Fr.Reg T L Cadm P H' gasExponent (ε₂ * errCap H') →
        F.Reg T L Cadm P H' gasExponent (ε₂ * errCap H') →
        C.IsCorrection L Cadm P H' gasExponent (H' ^ (-(1 / 4 : ℝ))) →
        Gs.Reg L Cadm H' gasExponent (seedCap P H') →
        ∃ (F₂ : ErrFamily M) (G₂ : CovFamily M),
          F₂.Reg T L Cadm P H' rawExponent (ε₁ * errCap H') ∧ F₂.SquareShape ∧
          G₂.Reg L Cadm H' rawExponent (rawCovCap P H') ∧
          ∀ (m : ℕ) [NeZero m], LevelPeriod M L Cadm H' m →
          ∀ (act : TorusConfig M m → ℝ) (c0 : ℝ),
            (∀ V : TorusConfig M m,
              let Zv := gasSum (Bond := TorusBond m)
                (maskedReg M m (terminalCutoff P H') V (Kv.setWeight (levelRad H') m V))
                (fun _ _ => 0) ∅
              0 < Zv ∧ Real.log Zv = c0 - (act V + F.torusSum (levelRad H') m (terminalCutoff P H') V +
                C.bareSum (levelRad H') m V)) →
            ∃ c : ℝ, 0 < c ∧ ∀ V : TorusConfig M m,
              gasSum
                  (maskedReg M m (terminalCutoff P H') V fun X =>
                    Kv.setWeight (levelRad H') m V X + Fr.setWeight (levelRad H') m V X)
                  (Gs.torusWeight (levelRad H') m V) (badBonds M m (terminalCutoff P H') V) =
                c * Real.exp (-act V - F₂.torusSum (levelRad H') m (terminalCutoff P H') V) *
                  mandatorySum (G₂.torusWeight (levelRad H') m V)
                    (badBonds M m (terminalCutoff P H') V) := by
  obtain ⟨H₀, hH₀⟩ := exists_sizes
  refine ⟨min 1 (ε₁ / 6), lt_min one_pos (by linarith), fun L _ => ⟨0, 4, fun Cadm P _ hP => ⟨H₀,
    fun H' hH' Kv Fr F C Gs hKv hFr hF hC hGs => ?_⟩⟩⟩
  obtain ⟨hH1, hR, hH3, hs1, hs2, hs3⟩ := hH₀ H' hH'
  have hε : 6 * min 1 (ε₁ / 6) ≤ ε₁ := by linarith [min_le_right 1 (ε₁ / 6)]
  obtain ⟨F₂, G₂, h1, h2, h3, h4⟩ := raw_step_of_large G_kp (lt_min one_pos (by linarith))
    (min_le_left _ _) hε hP hH1 hR hH3 hs1 hs2 hs3 hKv hFr hF hC hGs
  exact ⟨F₂, G₂, h1, h2, h3, fun m _ hm act c0 h =>
    ⟨Real.exp c0, Real.exp_pos c0, h4 m hm act c0 fun V => (h V).2⟩⟩

end PCMMassGap
