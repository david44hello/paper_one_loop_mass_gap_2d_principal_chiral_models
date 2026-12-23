-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeCommon30B
public import PCMMassGap.Proofs.SectionThreeTests30B
public import PCMMassGap.Proofs.SectionThreeBoundsEnergy30B
public import PCMMassGap.Proofs.SectionThreeBoundsLists30B
public import PCMMassGap.Proofs.SectionThreeBoundsCover30B
public import PCMMassGap.Proofs.SectionThreeBoundsLayer30B
import Mathlib

/-!
# Section 3, bounds of the parts: volume bounds of the class and the first layer

`v1.tex` lines 862-932, 1277-1286 and 1328-1338.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-- The retained energy is measurable, for every cutoff.
TeX: 875-882. Existing tools: `retainedKineticEnergy30B_all_bounds`, `printedBondMask` measurability in
`PrintedMandatoryCover30B`. -/
theorem kinEnergy_measurable {M : PCMGroupRep} {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (d0 : ℝ) (h n : ℕ) [NeZero n] (t : ℝ) :
    Measurable (kinEnergy (M := M) fam d0 h n t) := by
  exact kinEnergy_measurable_aux fam d0 h n t

/-- On the small ball the energy is at most `C_E n² / H`, uniformly in the depth.
TeX: 1335-1338. Existing tools: `torusXKer_row_l1_bound`, `retainedKineticEnergy30B_all_bounds`,
`torusXAt_direct`, `torusXAt_aux_zero`. The turns `squareAct 0 g` only permute the sites.
Uses from O4 Lemma 4.2: `c0`, `hc0`, `hc0_le_one`, `X_aux`, `ell_moment`. -/
theorem kinEnergy_small_ball {M : PCMGroupRep} {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) {d0 : ℝ} (hd0 : 0 < d0)
    (hd0_lt : d0 < fam.c0 / 16) :
    ∃ CE : ℝ, 4 ≤ CE ∧ ∀ (h n : ℕ) [NeZero n] (P H : ℝ) (V : TorusConfig M n), 2 ≤ P → 8 ≤ H →
      torusMaxDistId M V ≤ H ^ (-(1 / 2 : ℝ)) →
      kinEnergy fam d0 h n (terminalCutoff P H) V ≤ CE * (n : ℝ) ^ 2 / H := by
  exact kinEnergy_small_ball_aux fam d0

/-- The regular part of a density of the class is at most `C_R n²`.
TeX: 1328-1332. Existing tools: `seven_slot_volume_bound_CR`, `renewed_regular_error_volume_and_delta_closure`.
A masked coordinate `y_o(x)` is bounded by the sum of the chords on a path inside the ball. -/
theorem regularPart_bound (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T)
    {σ B : ℝ} (hσ : 0 < σ) (hB : 0 ≤ B) (L : ℕ) (Cadm P : ℝ) (hP : 2 ≤ P) :
    ∃ CR H₀ : ℝ, 0 ≤ CR ∧ ∀ H : ℝ, H₀ ≤ H → ∀ b : ℝ, H / 2 ≤ b → b ≤ 2 * H →
      ∀ lists : CanonLists M σ, lists.CapLe B → ∀ S : ClassState M, InClass T L Cadm P H S →
      ∀ (n : ℕ) [NeZero n], LevelPeriod M L Cadm H n → ∀ V : TorusConfig M n,
        |S.regularPart T lists P H b n V| ≤ CR * (n : ℝ) ^ 2 := by
  exact Bd.regularPart_bound_aux T hσ hB L Cadm P

/-- The regular part is measurable. -/
theorem regularPart_measurable (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {σ : ℝ} (hσ : 0 < σ) (L : ℕ)
    (Cadm P H b : ℝ) (hP : 2 ≤ P) (hH : 8 ≤ H)
    (lists : CanonLists M σ) (S : ClassState M) (hS : InClass T L Cadm P H S)
    (n : ℕ) [NeZero n] (hn : LevelPeriod M L Cadm H n) :
    Measurable (S.regularPart T lists P H b n) := by
  exact Bd.regularPart_measurable_aux T L Cadm P H b (mul_pos (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _)) lists S hS n hn

/-- The cover factor is measurable. -/
theorem coverPart_measurable (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (L : ℕ) (Cadm P H : ℝ) (hH : 1 ≤ H)
    (S : ClassState M) (hS : InClass T L Cadm P H S)
    (n : ℕ) [NeZero n] (hn : LevelPeriod M L Cadm H n) :
    Measurable (S.coverPart P H n) := by
  exact Bd.coverPart_measurable_aux T L Cadm P H S hS n hn

/-- The cover factor is at most `exp(n²)`.
TeX: 1332-1334. Existing tool: `cover_upper_of_site_hit_sum`. The site-hit norm is at most `1`. -/
theorem coverPart_bound (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (L : ℕ) (Cadm P : ℝ) {H : ℝ}
    (hH : 1 ≤ H) (S : ClassState M) (hS : InClass T L Cadm P H S)
    (n : ℕ) [NeZero n] (hn : LevelPeriod M L Cadm H n) (V : TorusConfig M n) :
    |S.coverPart P H n V| ≤ Real.exp ((n : ℝ) ^ 2) := by
  exact Bd.coverPart_bound_aux T L Cadm P hH S hS n hn V

/-- The first layer: at depth zero the Boltzmann weight is in the class, with zero lists, zero
errors and the connected cover of the bad bonds.
TeX: 1280-1286, `[SharpO4, Section 7.1]`. A component `C` of bad bonds gets the load `|C|`.
Existing tools: `kinEnergy_zero`, `printedH0_exact_boltzmann_factorization`,
`printedH0_is_mandatory_cover`, `printedH0GuardedCompWeight_global_band_decay`,
`mandatory_cover_unique_eq_paddedComponents`, `printedH0_spin_site_hit_sum_le_exp_neg_quarter`.
Uses from O4 Lemma 4.2: `c0`, `hc0`, `hc0_le_one`, `X_aux`, `ell_zero` (through `kinEnergy_zero`). -/
theorem initial_state (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (σ : ℝ)
    {L : ℕ} (hL : 6 ≤ L) (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) {d0 : ℝ}
    (hd0 : 0 < d0) (hd0_lt : d0 < fam.c0 / 16) (Cadm P : ℝ) (hCadm : 0 < Cadm) (hP : 2 ≤ P) :
    ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H → ∀ b : ℝ, H / 2 ≤ b → b ≤ 2 * H →
      ∃ S : ClassState M, InClass T L Cadm P H S ∧
        ∀ (n : ℕ) [NeZero n], LevelPeriod M L Cadm H n → ∀ V : TorusConfig M n,
          classWeight T fam d0 (CanonLists.zero M σ) P 0 H b S n V = torusBoltzmannWeight M n b V := by
  exact Bd.initial_state_aux M T σ (by omega) fam hd0 hd0_lt Cadm P hP

end PCMMassGap
