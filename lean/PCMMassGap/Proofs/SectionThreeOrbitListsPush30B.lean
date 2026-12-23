-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitListsMono30B
import Mathlib

/-!
# Section 3, the canonical orbit: collecting equal monomials

`lst_push θ c x` is the sum of the coefficients `c i` with `θ i = x`. Weighted sums do not grow, and values do not change.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

section Push

variable {I X : Type} {A B : ℝ}

/-- Sum of the coefficients over a fiber. -/
noncomputable def lst_push (θ : I → X) (c : I → RPair) (x : X) : RPair := ∑' i : {i // θ i = x}, c i

lemma lst_push_sum_le (hA : 0 ≤ A) {θ : I → X} {c : I → RPair} {W : X → ℝ} (hW : ∀ x, 0 < W x)
    (hB : ∀ S : Finset I, ∑ i ∈ S, pairNorm A (c i) * W (θ i) ≤ B) (S : Finset X) :
    ∑ x ∈ S, pairNorm A (lst_push θ c x) * W x ≤ B := by
  set g : I → ℝ := fun i => pairNorm A (c i) * W (θ i) with hgdef
  have hg0 : ∀ i, 0 ≤ g i := fun i => mul_nonneg (pairNorm_nonneg hA _) (hW _).le
  have hg : Summable g := summable_of_sum_le hg0 hB
  have hgs : Summable fun p : (Σ x, {i // θ i = x}) => g p.2 := (Equiv.sigmaFiberEquiv θ).summable_iff.mpr hg
  have h1 : ∀ x, pairNorm A (lst_push θ c x) * W x ≤ ∑' i : {i // θ i = x}, g i := fun x => by
    have hs : Summable fun i : {i // θ i = x} => pairNorm A (c i) := by
      refine ((hgs.sigma_factor x).mul_right (W x)⁻¹).congr fun i => ?_
      simp only [hgdef]
      rw [i.2, mul_assoc, mul_inv_cancel₀ (hW x).ne', mul_one]
    calc _ ≤ (∑' i : {i // θ i = x}, pairNorm A (c i)) * W x :=
          mul_le_mul_of_nonneg_right (pairNorm_tsum_le hA hs) (hW x).le
      _ = _ := by
          rw [← tsum_mul_right]
          exact tsum_congr fun i => by simp only [hgdef]; rw [i.2]
  have h2 : ∑ x ∈ S, ∑' i : {i // θ i = x}, g i ≤ ∑' x, ∑' i : {i // θ i = x}, g i :=
    hgs.sigma.sum_le_tsum S fun x _ => tsum_nonneg fun i => hg0 i
  have h3 : ∑' x, ∑' i : {i // θ i = x}, g i = ∑' i, g i := by
    rw [← (Equiv.sigmaFiberEquiv θ).tsum_eq g]
    exact hgs.tsum_sigma.symm
  exact (Finset.sum_le_sum fun x _ => h1 x).trans
    (h2.trans (h3.le.trans (Real.tsum_le_of_sum_le hg0 hB)))

lemma lst_push_tsum (hA : 0 ≤ A) {θ : I → X} {c : I → RPair} {W : X → ℝ} (hW : ∀ x, 0 < W x)
    (hB : ∀ S : Finset I, ∑ i ∈ S, pairNorm A (c i) * W (θ i) ≤ B) {g : X → ℝ} {K : ℝ} (hg : ∀ x, |g x| ≤ K * W x) :
    (Summable fun i => g (θ i) • c i) ∧ (Summable fun x => g x • lst_push θ c x) ∧
      ∑' x, g x • lst_push θ c x = ∑' i, g (θ i) • c i := by
  have hw : Summable fun i => pairNorm A (c i) * W (θ i) :=
    summable_of_sum_le (fun i => mul_nonneg (pairNorm_nonneg hA _) (hW _).le) hB
  have hs : Summable fun i => g (θ i) • c i := by
    refine Summable.of_norm_bounded (hw.mul_left K) fun i => ?_
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ K * W (θ i) * pairNorm A (c i) :=
          mul_le_mul (hg _) (norm_le_pairNorm hA _) (norm_nonneg _) ((abs_nonneg _).trans (hg _))
      _ = _ := by ring
  have hgs : Summable fun p : (Σ x, {i // θ i = x}) => g (θ p.2) • c p.2 :=
    (Equiv.sigmaFiberEquiv θ).summable_iff.mpr hs
  have h1 : ∀ x, ∑' i : {i // θ i = x}, g (θ i) • c i = g x • lst_push θ c x := fun x => by
    unfold lst_push
    rw [← tsum_const_smul'']
    exact tsum_congr fun i => by rw [i.2]
  have h2 := hgs.sigma
  simp only [h1] at h2
  refine ⟨hs, h2, ?_⟩
  rw [← (Equiv.sigmaFiberEquiv θ).tsum_eq fun i => g (θ i) • c i]
  refine Eq.trans (tsum_congr fun x => (h1 x).symm) hgs.tsum_sigma.symm

end Push

end PCMMassGap
