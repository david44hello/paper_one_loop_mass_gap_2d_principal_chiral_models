-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvVertexBase30B
import Mathlib

/-!
# Section 3, the gas of one step: chords of moved configurations

`envv_chord_moved`: a strict bound of finitely many chords stays true for small parameters.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical Filter

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-- The chord of two spins that depend continuously on a parameter. -/
lemma envg_chord_cont {E : Type*} [TopologicalSpace E] {n : ℕ} [NeZero n] {W : E → TorusConfig M n}
    (hW : ∀ x, Continuous fun θ => W θ x) (e : TorusBond n) : Continuous fun θ => torusBondChord M n (W θ) e := by
  have h : ∀ x y, Continuous fun θ => M.chordDist (W θ x) (W θ y) := fun x y => by
    have h1 : Continuous fun θ => M.ρ (W θ x) - M.ρ (W θ y) :=
      (M.ρ_continuous.comp (hW x)).sub (M.ρ_continuous.comp (hW y))
    have h2 : ∀ i j, Continuous fun θ => (M.ρ (W θ x) - M.ρ (W θ y)) i j := fun i j =>
      (continuous_apply j).comp ((continuous_apply i).comp h1)
    unfold PCMGroupRep.chordDist frobNormSq frobInner
    refine Real.continuous_sqrt.comp ?_
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Complex.continuous_re.comp (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_)
    exact (continuous_star.comp (h2 j i)).mul (h2 j i)
  exact h _ _

/-- Moved chords stay below a strict bound for small parameters. -/
theorem envv_chord_moved (ch : LieChart M T) {n : ℕ} [NeZero n] {r : ℕ} (v : Fin r → TorusSite n → Fin M.dim → ℝ)
    (V : TorusConfig M n) {τ : ℝ} (S : Set (TorusBond n)) (h : ∀ e ∈ S, torusBondChord M n V e < τ) :
    ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), ∀ e ∈ S, torusBondChord M n (moveCfg M T v θ V) e ≤ τ := by
  have hmove : ∀ x, Continuous fun θ : Fin r → ℝ => moveCfg M T v θ V x := fun x => by
    unfold moveCfg
    exact (ch.exp_cont.comp (by fun_prop)).mul continuous_const
  refine eventually_all.2 fun e => ?_
  by_cases he : e ∈ S
  · have h0 : torusBondChord M n (moveCfg M T v 0 V) e < τ := by rw [moveCfg_zero]; exact h e he
    filter_upwards [(envg_chord_cont hmove e).continuousAt.eventually_lt continuousAt_const h0] with θ hθ _ using hθ.le
  · exact Eventually.of_forall fun θ h1 => absurd h1 he

end PCMMassGap
