-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitUnif30B
public import PCMMassGap.Proofs.SectionThreeCommon30B
import Mathlib

/-!
# Section 3, the canonical orbit: the orbit from its bounds

Lists with uniform bounds in the pair norms with the parameters `2 ^ h`, and numbers `κ_h` with the same kind of bound, form the canonical
orbit as soon as they satisfy the canonical step. The pair norm gives the exponential convergence of `κ_h`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

variable {M : PCMGroupRep} {σ : ℝ} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L}

/-- A bound in the pair norm bounds the norm of the first list. -/
lemma grw_norm_le {ι : Type*} {w : ι → ℝ} (hw : ∀ p, 0 ≤ w p) {A β : ℝ} (hA : 0 ≤ A) (c c' : WeightedL1 ι w)
    (h : ∀ S : Finset ι, ∑ p ∈ S, pairNorm A (c.coeff p, c'.coeff p) * w p ≤ β) : weightedL1Norm c ≤ β := by
  unfold weightedL1Norm
  refine Real.tsum_le_of_sum_le (fun p => mul_nonneg (abs_nonneg _) (hw p)) fun S => le_trans ?_ (h S)
  exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right
    ((norm_fst_le ((c.coeff p, c'.coeff p) : RPair)).trans (norm_le_pairNorm hA _)) (hw p)

/-- The bound of all seven norms from the bound in the pair norm. -/
lemma grw_capLe {A β : ℝ} (hA : 0 ≤ A) {l l' : CanonLists M σ} (h : PairCap A β l l') : l.CapLe β := by
  have hc : ∀ {n : ℕ} (p : (Fin n → Fin M.dim) × (Fin n → LatticeSite)), 0 ≤ pathWeight σ (pathParam p.2) :=
    fun p => (pathWeight_pathParam_pos σ p.2).le
  have hq : ∀ p, 0 ≤ quadPacketWeight σ p := fun p => (quadPacketWeight_pos σ p).le
  exact ⟨grw_norm_le hc hA _ _ h.P4, grw_norm_le hq hA _ _ h.I2, grw_norm_le hc hA _ _ h.P5, grw_norm_le hc hA _ _ h.I3,
    grw_norm_le hc hA _ _ h.P6, grw_norm_le hc hA _ _ h.I4, grw_norm_le hq hA _ _ h.J2⟩

/-- Numbers with a bound in the pair norms with the parameters `2 ^ h` converge at the rate `1/2`. -/
lemma grw_lim {kap : ℕ → ℝ} {G : ℝ} (hG : ∀ h : ℕ, pairNorm (2 ^ h) (kap h, kap (h + 1)) ≤ G) :
    ∃ k : ℝ, ∀ h : ℕ, |kap h - k| ≤ 2 * G * (1 / 2) ^ h := by
  have h1 : ∀ h : ℕ, dist (kap h) (kap (h + 1)) ≤ G * (1 / 2) ^ h := fun h => by
    have h2 := (diff_le_pairNorm (A := 2 ^ h) ((kap h, kap (h + 1)) : RPair)).trans (hG h)
    rw [Real.dist_eq, one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact h2
  obtain ⟨k, hk⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 2) G (by norm_num) h1)
  refine ⟨k, fun h => ?_⟩
  have h3 := dist_le_of_le_geometric_of_tendsto (1 / 2) G (by norm_num) h1 hk h
  rw [Real.dist_eq] at h3
  refine h3.trans (le_of_eq ?_)
  ring

/-- A larger number is a bound too. -/
lemma grw_pairCap_mono{A β β' : ℝ} (hβ : β ≤ β') {l l' : CanonLists M σ} (h : PairCap A β l l') : PairCap A β' l l' :=
  ⟨fun S => (h.P4 S).trans hβ, fun S => (h.I2 S).trans hβ, fun S => (h.P5 S).trans hβ, fun S => (h.I3 S).trans hβ,
    fun S => (h.P6 S).trans hβ, fun S => (h.I4 S).trans hβ, fun S => (h.J2 S).trans hβ⟩

/-- **The orbit from its bounds.** -/
theorem orbit_of_caps (hL : 6 ≤ L) {lists : ℕ → CanonLists M σ} {kap : ℕ → ℝ} (h0 : lists 0 = CanonLists.zero M σ)
    (hinv : ∀ h, (lists h).IsInvariant T)
    (hcap : ∃ β : ℝ, 0 ≤ β ∧ ∀ h : ℕ, PairCap (2 ^ h) β (lists h) (lists (h + 1)))
    (hkap : ∃ G : ℝ, ∀ h : ℕ, pairNorm (2 ^ h) (kap h, kap (h + 1)) ≤ G)
    (hstep : ∀ h, (fullModel T fam spec h (lists h)).IsCanonicalStep (lists (h + 1)) (sectionFourAlpha M T hL fam h) (kap h)) :
    Nonempty (CanonOrbit T hL fam spec σ) := by
  obtain ⟨b, hb, hcap⟩ := hcap
  obtain ⟨G, hG⟩ := hkap
  have hG0 : 0 ≤ G := (pairNorm_nonneg (by positivity) _).trans (hG 0)
  obtain ⟨k, hk⟩ := grw_lim hG
  refine ⟨{
    lists := lists
    kappa := kap
    B := b + 2 * G
    kappa_lim := k
    rho := 1 / 2
    lists_zero := h0
    B_nonneg := by positivity
    lists_cap := fun h => grw_capLe (by positivity) (grw_pairCap_mono (by linarith) (hcap h))
    lists_inv := hinv
    rho_nonneg := by norm_num
    rho_lt_one := by norm_num
    kappa_bound := fun h => ?_
    kappa_conv := fun h => (hk h).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    step := hstep }⟩
  have h1 := (norm_fst_le ((kap h, kap (h + 1)) : RPair)).trans ((norm_le_pairNorm (by positivity) _).trans (hG h))
  rw [Real.norm_eq_abs] at h1
  simp only at h1
  linarith

end PCMMassGap
