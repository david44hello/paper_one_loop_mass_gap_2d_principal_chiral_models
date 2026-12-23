-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitNewAlpha30B
public import PCMMassGap.Proofs.SectionThreeOrbitCtx30B
import Mathlib

/-!
# Section 3, the canonical orbit: the canonical orbit

* `exists_torCtx_orbit`: the data of a step for one rate `τ` that depends on the constants `K` only.
* `canonical_orbit_exists_proof`: the orbit, from `nxt_identity`, `nxt_inv`, `nxt_caps`, `nxt_alpha`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-- **The data of a step.** The rate `τ` depends on the constants `K` only. -/
theorem exists_torCtx_orbit (K : O4Consts) : ∃ τ : ℝ, 0 < τ ∧ 7 * τ ≤ K.m_op ∧ ∃ L₀ : ℕ, 16 ≤ L₀ ∧
    ∀ (L : ℕ) (hL : 6 ≤ L) [NeZero L], L₀ ≤ L → ∀ fam : ScalarBlockOperatorFamily smoothL5Profile1D L, K.For fam →
    ∀ (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      IsLieFrame M T → ∀ (δ : ℝ) (hδ : 0 < δ) (hδ_le : δ ≤ generalTubeMaxRadius M hM / 2),
        TorCtx M T L fam (groupSpec M hM L hL δ hδ hδ_le) τ := exists_torCtx_proof K

/-- The lists of depth `0` are invariant. -/
lemma nxt_zero_inv {M : PCMGroupRep} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (σ : ℝ) :
    (CanonLists.zero M σ).IsInvariant T := by
  have h1 : ∀ n, ColorList.IsInvariant T (weightedL1Zero : ColorList M n σ) := fun n =>
    ⟨fun u r b => by simp [weightedL1Zero], fun g r a => by simp [weightedL1Zero]⟩
  exact ⟨h1 4, h1 5, h1 3, h1 6, h1 4⟩

/-- The statement of `canonical_orbit_exists`. -/
theorem canonical_orbit_exists_proof (S4 : SharpO4ClusterBlockInputs) (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hT : IsLieFrame M T) (K : O4Consts) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ K.m_op / 4 ∧ ∃ L₀ : ℕ, 16 ≤ L₀ ∧
      ∀ (L : ℕ) (hL : 6 ≤ L) [NeZero L], L₀ ≤ L → (∃ k : ℕ, L = 2 ^ k) →
      ∀ fam : ScalarBlockOperatorFamily smoothL5Profile1D L, K.For fam → SectionFourRates fam →
      ∀ (δ : ℝ) (hδ : 0 < δ) (hδ_le : δ ≤ generalTubeMaxRadius M hM / 2),
        Nonempty (CanonOrbit T hL fam (groupSpec M hM L hL δ hδ hδ_le) σ) := by
  obtain ⟨τ, hτ, hτm, L₁, hL₁, hctx⟩ := exists_torCtx_orbit K
  set σ : ℝ := τ / 200000 with hσdef
  have hσ0 : 0 < σ := by positivity
  have hστ : 200000 * σ ≤ τ := by rw [hσdef]; linarith
  have hσK : σ ≤ K.m_op / 4 := by rw [hσdef]; linarith
  obtain ⟨L₂, hL₂, hcaps⟩ := nxt_caps S4 K hσ0 (hσK.trans (by linarith [K.m_op_pos])) hστ
  obtain ⟨L₃, hL₃⟩ := exists_nat_ge (7 * τ / σ)
  refine ⟨σ, hσ0, hσK, max L₁ (max L₂ L₃), hL₁.trans (le_max_left _ _), fun L hL _ hLL _ fam hfam hrates δ hδ hδ_le => ?_⟩
  have H := hctx L hL ((le_max_left _ _).trans hLL) fam hfam M hM T hT δ hδ hδ_le
  have hσL : 7 * τ ≤ σ * L := by
    have h1 : (L₃ : ℝ) ≤ L := by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hLL
    have h2 := (div_le_iff₀ hσ0).mp (hL₃.trans h1)
    linarith
  set spec := groupSpec M hM L hL δ hδ hδ_le with hspec
  have hgood : ∀ h, (nxtOrb T fam spec τ h : CanonLists M σ).IsInvariant T ∧
      AlpSame T H.six fam h (nxtOrb T fam spec τ h : CanonLists M σ).P4 := fun h => by
    induction h with
    | zero => exact ⟨nxt_zero_inv T σ, alpSame_zero T H.six fam σ⟩
    | succ h ih => exact ⟨nxt_inv H hσ0 hστ hσL h ih.1, (nxt_alpha H hrates hσ0 hστ hσL h ih.1 ih.2).2⟩
  obtain ⟨hcap, hkap⟩ := hcaps L (((le_max_left _ _).trans (le_max_right _ _)).trans hLL) hσL fam hfam M T spec H fun h => (hgood h).1
  refine orbit_of_caps hL (lists := nxtOrb T fam spec τ) (kap := fun h => nxtK T fam spec τ h (nxtOrb T fam spec τ h)) rfl
    (fun h => (hgood h).1) hcap hkap fun h => ?_
  have hal := (nxt_alpha H hrates hσ0 hστ hσL h (hgood h).1 (hgood h).2).1
  rw [← hal]
  exact canonicalStep_of_identity H hσL h (hgood h).1 (hgood (h + 1)).1 _ _
    (fun j => Pkd T fam spec τ h (nxtOrb T fam spec τ h : CanonLists M σ) ((j : ℕ) + 1) 0 fun _ => 0)
    fun U hU h0 j => by
      have h1 := nxt_identity H hσ0 hστ hσL h (hgood h).1 hU h0 j
      have h2 : Pkd T fam spec τ h (nxtOrb T fam spec τ h : CanonLists M σ) ((j : ℕ) + 1) 0 U =
          Pkd T fam spec τ h (nxtOrb T fam spec τ h : CanonLists M σ) ((j : ℕ) + 1) 0 fun _ => 0 := by
        have h3 := pkd_smul (T := T) (fam := fam) (spec := spec) (τ := τ) h (nxtOrb T fam spec τ h : CanonLists M σ) ((j : ℕ) + 1) 0 0 U
        simp only [zero_mul, pow_zero, one_mul] at h3
        exact h3.symm
      rw [h1, h2]
      rfl

end PCMMassGap
