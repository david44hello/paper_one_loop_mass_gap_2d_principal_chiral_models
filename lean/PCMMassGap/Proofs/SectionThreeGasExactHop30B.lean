-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactShape30B
public import PCMMassGap.Proofs.SectionThreeGasEnvelope30B
import Mathlib

/-!
# Section 3, the gas of one step: letters of sets that fall apart

A quadratic or determinant letter vanishes unless its sites are joined by steps of length `2 R`. This is read off
from the envelope of the letters.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

/-- **Letters of sets that fall apart vanish.** Their envelope `maj` is zero. -/
theorem exa_regime_hop (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m → exa_Hop 𝒟 m := by
  refine ((letter_envelope M hM T hT ch K hd0 hd0_lt hσ).and (exa_regime M hM T hT ch K d0 σ)).mono ?_
  rintro 𝒟 ⟨hE, hD⟩ m _ hm J hJ
  have key : ∀ x : ℝ, |Real.exp x - 1| ≤ 0 → x = 0 := fun x hx => by
    have h1 := abs_nonpos_iff.1 hx
    have h2 : Real.exp x = Real.exp 0 := by rw [Real.exp_zero]; linarith
    exact Real.exp_injective h2
  have hV : ∀ e : TorusBond m, torusBondChord M m (fun _ => (1 : M.G)) e ≤ 𝒟.t' := fun e => by
    have h1 : torusBondChord M m (fun _ => (1 : M.G)) e = M.chordDist 1 1 := rfl
    have h2 : M.chordDist (1 : M.G) 1 = 0 := by simp [PCMGroupRep.chordDist, frobNormSq, frobInner]
    rw [h1, h2]; exact hD.sc.t'_pos.le
  constructor
  · intro Pt Z
    have h1 := (hE m hm (.quad J) (fun h => h) (fun s h => by cases h)).1 𝒟.t' (Or.inl rfl) Pt trivial (fun _ => 1)
      (fun e _ _ _ => hV e) (fun _ => 1) (fun _ => ⟨0, 0⟩) Z
    have h2 : 𝒟.maj m (.quad J) = 0 := ite_eq_right hJ
    rw [h2, zero_div, zero_mul] at h1
    exact key _ h1
  · intro Pt
    have h1 := (hE m hm (.det J) (fun h => h) (fun s h => by cases h)).1 𝒟.t' (Or.inl rfl) Pt trivial (fun _ => 1)
      (fun e _ _ _ => hV e) (fun _ => 1) (fun _ => ⟨0, 0⟩) 0
    have h2 : 𝒟.maj m (.det J) = 0 := ite_eq_right hJ
    rw [h2, zero_div, zero_mul] at h1
    exact key _ h1

end PCMMassGap
