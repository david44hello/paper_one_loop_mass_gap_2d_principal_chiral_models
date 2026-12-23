-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSectorBase30B
import PCMMassGap.Proofs.SectionThreeGasSectorCoverSum30B
import Mathlib

/-!
# Sector identity: cover and regular part as finite sums

`v1.tex` lines 903-913 and 1013-1022. The labels of the state that do not vanish fit into the torus, so the cover and the
regular part are finite sums over atoms.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

/-- The radius of the input level is positive. -/
lemma secv_rad_pos (h : 𝒟.SecOK) : 1 ≤ 𝒟.R := by
  have h1 := h.rng
  have h2 : (6 : ℝ) ≤ 𝒟.L := by exact_mod_cast h.hL
  by_contra hR
  have h3 : 𝒟.R = 0 := by omega
  rw [h3] at h1
  have h4 : ((kernelRange 0 : ℕ) : ℝ) = 0 := by unfold kernelRange; simp
  rw [h4] at h1
  linarith

/-- The weight of a pair (support, inventory) is the sum over the covering atoms with this pair. -/
lemma secv_weight (h : 𝒟.SecOK) (q : TorusConfig M (m * 𝒟.L)) (X : Finset (TorusSite (m * 𝒟.L)))
    (D : Finset (TorusBond (m * 𝒟.L))) :
    𝒟.S.cov.torusWeight 𝒟.R (m * 𝒟.L) q X D =
      ∑ α ∈ Finset.univ.filter (fun α : Atom m 𝒟.L => α.IsCov ∧ (α.covSites, α.covInv) = (X, D)),
        𝒟.secCov m q α := by
  rw [secv_atom_sum, Fintype.sum_prod_type]
  unfold CovFamily.torusWeight
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ => ?_) rfl
  rw [secv_tsum_cov (m * 𝒟.L), Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl fun X₁ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun D₁ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h1 : ∀ g : Fin 8, 𝒟.secCov m q (.covB x X₁ D₁ s g) =
        if IsShort (m * 𝒟.L) 𝒟.R s then 𝒟.S.cov.bulk X₁.1 D₁.1 s (anchoredCfg q x) / 8 else 0 :=
      fun _ => rfl
    simp only [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    by_cases hs : IsShort (m * 𝒟.L) 𝒟.R s
    · by_cases hp : (X₁.1.image fun z => x + projTorus (m * 𝒟.L) z) = X ∧
          (D₁.1.image fun e => (x + projTorus (m * 𝒟.L) e.1, e.2)) = D
      · rw [ite_eq_left ⟨hs, hp⟩, ite_eq_left hp, ite_eq_left hs]; push_cast; ring
      · rw [ite_eq_right fun h2 => hp h2.2, ite_eq_right hp, mul_zero]
    · rw [ite_eq_right fun h2 => hs h2.1, ite_eq_right hs, ite_self, mul_zero]
  · intro X₁ D₁ s hne
    have h1 : IsShort (m * 𝒟.L) 𝒟.R s ∧ (X₁.image fun z => x + projTorus (m * 𝒟.L) z) = X ∧
        (D₁.image fun e => (x + projTorus (m * 𝒟.L) e.1, e.2)) = D := by
      by_contra h1; exact hne (ite_eq_right h1)
    have h2 : 𝒟.S.cov.bulk X₁ D₁ s ≠ 0 := fun h0 => hne (by
      refine (ite_eq_left h1).trans ?_
      show 𝒟.S.cov.bulk X₁ D₁ s _ = 0
      rw [h0]; rfl)
    obtain ⟨-, k0, -, kD, kR⟩ := h.state.cov_reg.bulk_shape X₁ D₁ s h2
    have hb := secv_ball h1.1 k0 kR
    exact ⟨hb, fun e he => Finset.mem_product.2 ⟨hb (kD e he).1, Finset.mem_univ _⟩,
      secv_load (secv_rad_pos h) h1.1⟩

/-- The old errors of one anchor are a finite sum over supports and loads. -/
lemma secv_anchor (h : 𝒟.SecOK) (hm : 𝒟.Period m) (q : TorusConfig M (m * 𝒟.L)) (x : TorusSite (m * 𝒟.L)) :
    𝒟.S.err.anchorSum 𝒟.R (m * 𝒟.L) 𝒟.t q x =
      (∑ X, ∑ s, 𝒟.secOldB m q x X s) + ∑ X, 𝒟.secOldW m q x X := by
  unfold ErrFamily.anchorSum
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [secv_tsum_err (m * 𝒟.L)]
    · rfl
    · intro X s hne
      have h1 : IsShort (m * 𝒟.L) 𝒟.R s ∧ GoodOn M 𝒟.t X (anchoredCfg q x) := by
        by_contra h1; exact hne (ite_eq_right h1)
      have h2 : 𝒟.S.err.bulk X s ≠ 0 := fun h0 => hne (by
        refine (ite_eq_left h1).trans ?_
        show 𝒟.S.err.bulk X s _ = 0
        rw [h0]; rfl)
      obtain ⟨-, k0, -, kR⟩ := h.state.err_reg.bulk_shape X s h2
      exact ⟨secv_ball h1.1 k0 kR, secv_load (secv_rad_pos h) h1.1⟩
  · have h1 : ∀ X : Finset (TorusSite (m * 𝒟.L)), GoodOnTorus M (m * 𝒟.L) 𝒟.t X q →
        Summable fun s : ℕ => 𝒟.S.err.wind (m * 𝒟.L) x X s q := fun X hX =>
      secv_wind_summable h.norms h.t_pos (h.period m hm) x X q hX
    rw [secv_tsum_prod]
    · refine Finset.sum_congr rfl fun X _ => ?_
      unfold secOldW
      by_cases hX : GoodOnTorus M (m * 𝒟.L) 𝒟.t X q
      · simp only [hX, ite_true]
      · simp only [hX, ite_false, tsum_zero]
    · intro X
      by_cases hX : GoodOnTorus M (m * 𝒟.L) 𝒟.t X q
      · simpa only [hX, ite_true] using h1 X hX
      · simpa only [hX, ite_false] using summable_zero

/-- **The cover.** The mandatory cover is the sum over the admissible families of covering labels whose inventories
are exactly the bad bonds. A bulk label is replaced by its eight copies of weight `1/8`. -/
theorem sec_cover_expand (h : 𝒟.SecOK) (hm : 𝒟.Period m) (q : TorusConfig M (m * 𝒟.L)) :
    𝒟.S.coverPart 𝒟.P 𝒟.H (m * 𝒟.L) q =
      ∑ C : Finset (Atom m 𝒟.L), if 𝒟.SecCovFam m C ∧ covBonds C = badBonds M (m * 𝒟.L) 𝒟.t q then
        ∏ α ∈ C, 𝒟.secCov m q α else 0 := by
  refine (secv_mandatory_expand Atom.IsCov Atom.covSites Atom.covInv (𝒟.secCov m q) _ _
    (secv_weight h q)).trans (Finset.sum_congr rfl fun C _ => ?_)
  by_cases hC : 𝒟.SecCovFam m C ∧ covBonds C = badBonds M (m * 𝒟.L) 𝒟.t q
  · exact (ite_eq_left hC).trans (ite_eq_left hC).symm
  · exact (ite_eq_right hC).trans (ite_eq_right hC).symm

/-- **The regular part** is a finite sum over lists, the affine remainder and old errors. -/
theorem sec_regular (h : 𝒟.SecOK) (hm : 𝒟.Period m) (q : TorusConfig M (m * 𝒟.L)) :
    𝒟.S.regularPart 𝒟.T 𝒟.lists 𝒟.P 𝒟.H 𝒟.b (m * 𝒟.L) q = 𝒟.secReg m q := by
  unfold ClassState.regularPart secReg
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [add_assoc (𝒟.secList m q x + 𝒟.secTheta m q x)]
  exact congrArg (𝒟.secList m q x + 𝒟.secTheta m q x + ·) (secv_anchor h hm q x)

end GasData

end PCMMassGap
