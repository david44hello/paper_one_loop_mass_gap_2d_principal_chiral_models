-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeCommon30B
public import PCMMassGap.Proofs.SectionThreeVacuumParts30B
import Mathlib

/-!
# Section 3, the vacuum part: the logarithm of the smooth part

`v1.tex` lines 1255-1266, `[SharpO4, Section 5.6]`, the comparison of the exact logarithm with the
canonical lists.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-- The polymers of the smooth part form a regular family `Kv` of small norm. The logarithm of
their gas is, up to a constant, minus the sum of

* the shift `(α_h + κ_h / b) E'` of the kinetic energy,
* the lists of depth `h + 1`, written with the coupling `b + α_h + κ_h / b`, with their masks,
* a regular family `F` of norm at most `ε` times the output cap (its true size is `g^{4.6}`),
* corrections `C`, which vanish unless a bond inside their support is bad.

The statement concerns one explicit smooth model of finite range. It does not involve old errors, old
covers, or seeds.

Order of choice: `L`, then the orbit, then `Cadm` and `P`, then `ε`, then `H'`.

TeX: 1167-1216 (use of the canonical step), 1255-1266, 1267-1273. O4: Section 5.6 from (5.38), and the
insertion of the kinetic terms in Section 5.7, p. 54.
Existing tools: `cumulant_second_order_asymp_with_truncation`, `taylor_order5_inflation_bound`,
`summed_inflated_order5_tail_le`, `centeredGaussProb_block_factorize`,
`exterior_window_resolvent_and_tensor_logdet`, `same_family_folded_deficit_and_all_good_eq`,
`kotecky_preiss_finite_empty_bg`, `mask_complement_letter_bound`.
Uses from O4 Lemma 4.2: `X_direct`, `X_aux`, `ell_moment`, `N_col_moment`, `M_translation`,
`N_translation`. -/
theorem vacuum_log (G_kp : KoteckyPreissFacts) (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hT : IsLieFrame M T) (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16)
    (hσ : 0 < σ) :
    ∃ L₀ : ℕ, 16 ≤ L₀ ∧
      ∀ (L : ℕ) (hL : 6 ≤ L) [NeZero L], L₀ ≤ L → (∃ k : ℕ, L = 2 ^ k) →
      ∀ fam : ScalarBlockOperatorFamily smoothL5Profile1D L, K.For fam → SectionFourRates fam →
      ∀ (δ : ℝ) (hδ : 0 < δ) (hδ_le : δ ≤ generalTubeMaxRadius M hM / 2)
        (orb : CanonOrbit T hL fam (groupSpec M hM L hL δ hδ hδ_le) σ),
      ∃ Cadm₀ P₀ : ℝ, ∀ Cadm P : ℝ, Cadm₀ ≤ Cadm → P₀ ≤ P → ∀ ε : ℝ, 0 < ε →
      ∃ H₀ : ℝ, ∀ H' : ℝ, H₀ ≤ H' →
        let H := H' + blockGamma M L
        ∀ (h : ℕ) (b : ℝ), H / 2 ≤ b → b ≤ 2 * H →
        ∃ Kv F C : ErrFamily M,
          Kv.Reg T L Cadm P H' gasExponent (H' ^ (-(2 / 5 : ℝ))) ∧
          F.Reg T L Cadm P H' gasExponent (ε * errCap H') ∧
          C.IsCorrection L Cadm P H' gasExponent (H' ^ (-(1 / 4 : ℝ))) ∧
          ∀ (m : ℕ) [NeZero m], LevelPeriod M L Cadm H' m →
            (∀ (V : TorusConfig M m) (X : Finset (TorusSite m)),
              GoodOnTorus M m (terminalCutoff P H') X V →
              (shortModel T fam (groupSpec M hM L hL δ hδ hδ_le) h (orb.lists h)
                (levelRad H)).vacActivity m (levelRad H) (levelRad H') (terminalCutoff P H) b V X =
                  Kv.setWeight (levelRad H') m V X) ∧
            ∃ c0 : ℝ, ∀ V : TorusConfig M m,
              let Zv := gasSum (Bond := TorusBond m)
                (maskedReg M m (terminalCutoff P H') V (Kv.setWeight (levelRad H') m V))
                (fun _ _ => 0) ∅
              0 < Zv ∧ Real.log Zv = c0 -
                (((sectionFourAlpha M T hL fam h + orb.kappa h / b) *
                    kinEnergy fam d0 (h + 1) m (terminalCutoff P H') V +
                  listsSum T (orb.lists (h + 1)) P H' (orb.nextB h b) m V) +
                  F.torusSum (levelRad H') m (terminalCutoff P H') V + C.bareSum (levelRad H') m V) := by
  obtain ⟨L₀, h16, h1⟩ := (vacuum_parts G_kp M hM T hT K hd0 hd0_lt hσ).eps (fun ε => ε / 3) fun ε hε => by
    positivity
  refine ⟨L₀, h16, fun L hL _ hL₀ hk fam hK hr δ hδ hδ_le orb => ?_⟩
  obtain ⟨C₀, P₀, h2⟩ := h1 L hL inferInstance hL₀ hk fam hK hr δ hδ hδ_le orb
  refine ⟨C₀, P₀, fun Cadm P hC hP ε hε => ?_⟩
  obtain ⟨H₀, h3⟩ := h2 Cadm P hC hP ε hε
  refine ⟨H₀, fun H' hH => ?_⟩
  intro H h b hb hb'
  have h4 := log_of_parts G_kp (h3 H' hH h b hb hb')
  rw [show 3 * (ε / 3) = ε by ring] at h4
  exact h4

end PCMMassGap
