-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactId30B
public import PCMMassGap.Proofs.SectionThreeReserveDirect30B
import Mathlib

/-!
# Section 3, the gas of one step: the two output cutoffs agree at good configurations

Where all output bonds are good, the clipped stacks, the masks and the row energies are the same for the cutoffs
`t'` and `4 t'`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

section Good

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

/-- A bond read on a turned field is a bond of the field. -/
lemma exa_turn_bond (V : TorusConfig M m) (g : Fin 8) (f : TorusBond m) :
    torusBondChord M m (fun y => V (coarseTurn m g y)) f = torusBondChord M m V (exa_bond g (coarseTurn m g f.1) f.2) ∧
      ({bondEnd1 (exa_bond g (coarseTurn m g f.1) f.2), bondEnd2 (exa_bond g (coarseTurn m g f.1) f.2)} :
        Finset (TorusSite m)) = {coarseTurn m g (bondEnd1 f), coarseTurn m g (bondEnd2 f)} := by
  have h1 : coarseTurn m g (bondEnd2 f) = coarseTurn m g f.1 + projTorus m (squareSym g (exa_unit f.2)) := by
    rw [exa_step_eq, vac_proj_sym]
    exact vac_act_add 0 g f.1 _
  have h2 := exa_bond_ends g (coarseTurn m g f.1) f.2
  rw [← h1] at h2
  refine ⟨?_, h2⟩
  rw [exa_chord, exa_chord]
  have h4 : ({bondEnd1 (exa_bond g (coarseTurn m g f.1) f.2), bondEnd2 (exa_bond g (coarseTurn m g f.1) f.2)} :
      Set (TorusSite m)) = {coarseTurn m g f.1, coarseTurn m g (bondEnd2 f)} := by
    rw [← Finset.coe_pair, ← Finset.coe_pair, h2]
  rcases Set.pair_eq_pair_iff.1 h4 with ⟨h5, h6⟩ | ⟨h5, h6⟩
  · rw [h5, h6]; rfl
  · rw [h5, h6]; exact chordDist_comm_cov M _ _

variable (h𝒟 : exa_Scales 𝒟) (hm : 64 * 𝒟.R ≤ m) {B : Finset (TorusSite m)} {Rad : ℕ} {V : TorusConfig M m}
  (hgood : ∀ e : TorusBond m, exa_reg B Rad (bondEnd1 e) → exa_reg B Rad (bondEnd2 e) → torusBondChord M m V e ≤ 𝒟.t')
include h𝒟 hgood

lemma exa_good_turn (g : Fin 8) (f : TorusBond m) (h1 : exa_reg B Rad (coarseTurn m g (bondEnd1 f)))
    (h2 : exa_reg B Rad (coarseTurn m g (bondEnd2 f))) :
    torusBondChord M m (fun y => V (coarseTurn m g y)) f ≤ 𝒟.t' := by
  obtain ⟨h3, h4⟩ := exa_turn_bond V g f
  rw [h3]
  have key : ∀ z ∈ ({bondEnd1 (exa_bond g (coarseTurn m g f.1) f.2), bondEnd2 (exa_bond g (coarseTurn m g f.1) f.2)} :
      Finset (TorusSite m)), exa_reg B Rad z := by
    intro z hz
    rw [h4] at hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact h1
    · rw [Finset.mem_singleton.1 hz]; exact h2
  exact hgood _ (key _ (Finset.mem_insert_self _ _)) (key _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))

/-- All masks near the region are on. -/
lemma exa_good_mask {τ : ℝ} (hτ : 𝒟.t' ≤ τ) (E : CoarseRow m)
    (hE : ∃ b ∈ B, torusSiteDist m b (coarseTurn m E.1 E.2.2) + exa_e 𝒟 ≤ Rad) : 𝒟.model.coarseMask m τ V E := by
  have he := h𝒟.e_pos
  unfold StepModel.coarseMask printedBondMask
  rw [decide_eq_true_eq]
  intro f
  set k := symmBondDist m (E.2.2, decide (E.2.1 = 3)) f with hk
  rcases Nat.lt_or_ge (k + 1) (exa_e 𝒟) with h1 | h1
  · -- both ends are in the region
    obtain ⟨b, hb, hbE⟩ := hE
    have hends : torusSiteDist m E.2.2 (bondEnd1 f) ≤ k + 1 ∧ torusSiteDist m E.2.2 (bondEnd2 f) ≤ k + 1 := by
      have t0 := torusSiteDist_bondEnds_le_one m ((E.2.2, decide (E.2.1 = 3)) : TorusBond m)
      have t0' := torusSiteDist_bondEnds_le_one m f
      have t1 := torusSiteDist_triangle m E.2.2 (bondEnd2 ((E.2.2, decide (E.2.1 = 3)) : TorusBond m)) (bondEnd1 f)
      have t2 := torusSiteDist_triangle m E.2.2 (bondEnd2 ((E.2.2, decide (E.2.1 = 3)) : TorusBond m)) (bondEnd2 f)
      have t3 := torusSiteDist_triangle m E.2.2 (bondEnd1 f) (bondEnd2 f)
      have t4 := torusSiteDist_triangle m E.2.2 (bondEnd2 f) (bondEnd1 f)
      rw [torusSiteDist_symm m (bondEnd2 f)] at t4
      rw [hk]
      unfold symmBondDist
      split_ifs with heq
      · rw [← heq]
        exact ⟨(torusSiteDist_self _ _).trans_le (Nat.zero_le _), t0⟩
      · unfold endpointMinDist
        simp only [bondEnd1] at *
        omega
    have hreg : ∀ z, torusSiteDist m E.2.2 z ≤ k + 1 → exa_reg B Rad (coarseTurn m E.1 z) := by
      intro z hz
      refine ⟨b, hb, ?_⟩
      have t := torusSiteDist_triangle m b (coarseTurn m E.1 E.2.2) (coarseTurn m E.1 z)
      rw [exa_Sim.exa_dist_turnC] at t
      omega
    refine (exa_good_turn h𝒟 hgood E.1 f (hreg _ hends.1) (hreg _ hends.2)).trans (hτ.trans ?_)
    refine le_mul_of_one_le_right (h𝒟.t'_pos.le.trans hτ) (Real.one_le_exp ?_)
    have : 0 < maskLen 𝒟.fam := by unfold maskLen; have := 𝒟.fam.hm_op; positivity
    exact div_nonneg (Nat.cast_nonneg _) this.le
  · exact (torusBondChord_le_diam M m _ _).trans ((h𝒟.maskC k h1).trans
      (mul_le_mul_of_nonneg_right hτ (Real.exp_pos _).le))

/-- The chord of a direct row is the chord of its bond. -/
lemma exa_good_chord (hc0 : 0 < 𝒟.fam.c0) (E : CoarseRow m) (hi : (E.2.1 : ℕ) < 2)
    (hE : ∃ b ∈ B, torusSiteDist m b (coarseTurn m E.1 E.2.2) + exa_e 𝒟 ≤ Rad) :
    𝒟.model.rowChord (𝒟.model.coarseStack m V E) ≤ 𝒟.t' := by
  have he := h𝒟.e_pos
  obtain ⟨g, i, Y⟩ := E
  obtain ⟨j, rfl⟩ : ∃ j : Fin 2, i = ⟨j.1, Nat.lt_add_right 2 j.2⟩ := ⟨⟨i.1, hi⟩, rfl⟩
  have hcut : ∀ d : ℝ, d ≤ 𝒟.L → 𝒟.model.cut d := fun d hd => by
    change d ≤ kernelRange 𝒟.R
    have : (𝒟.L : ℝ) ≤ kernelRange 𝒟.R := by exact_mod_cast (by have := h𝒟.range; omega : 𝒟.L ≤ kernelRange 𝒟.R)
    linarith
  have h1 := 𝒟.model.coarseStack_direct (m := m) hcut V g j Y
  rw [h1, StepModel.rowChord_direct]
  have h2 := exa_good_turn h𝒟 hgood g (Y, decide (j = 1)) (by
    obtain ⟨b, hb, hd⟩ := hE
    exact ⟨b, hb, by simp only [bondEnd1]; simp only at hd; omega⟩) (by
    obtain ⟨b, hb, hd⟩ := hE
    refine ⟨b, hb, ?_⟩
    have t := torusSiteDist_triangle m b (coarseTurn m g Y) (coarseTurn m g (bondEnd2 ((Y, decide (j = 1)) : TorusBond m)))
    rw [exa_Sim.exa_dist_turnC] at t
    have t0 := torusSiteDist_bondEnds_le_one m ((Y, decide (j = 1)) : TorusBond m)
    simp only [bondEnd1] at t0
    simp only at hd
    omega)
  rw [exa_chord] at h2
  refine le_trans (le_of_eq ?_) h2
  rw [chordDist_comm_cov]
  fin_cases j <;> rfl

/-- **At good configurations the two cutoffs agree.** -/
theorem exa_tauAg_good (hc0 : 0 < 𝒟.fam.c0) {τ τ' : ℝ} (hτ : 𝒟.t' ≤ τ) (hτ' : 𝒟.t' ≤ τ') :
    (exa_idSim h𝒟 hm B Rad).TauAg τ τ' V V := by
  have hreg : ∀ E : CoarseRow m, (exa_idSim h𝒟 hm B Rad).In 1 (coarseTurn m E.1 E.2.2) →
      ∃ b ∈ B, torusSiteDist m b (coarseTurn m E.1 E.2.2) + exa_e 𝒟 ≤ Rad := by
    rintro E ⟨b, hb, h⟩
    exact ⟨b, hb, by rwa [one_mul] at h⟩
  have hζ : ∀ {τ}, 𝒟.t' ≤ τ → ∀ E : CoarseRow m, (∃ b ∈ B, torusSiteDist m b (coarseTurn m E.1 E.2.2) + exa_e 𝒟 ≤ Rad) →
      𝒟.model.zeta m τ V E = 𝒟.model.coarseStack m V E := by
    intro τ hτ E hE
    unfold StepModel.zeta
    by_cases hi : (E.2.1 : ℕ) < 2
    · have := (exa_good_chord h𝒟 hgood hc0 E hi hE).trans hτ
      simp only [hi, if_true, this]
    · have := exa_good_mask h𝒟 hgood hτ E hE
      simp only [hi, if_false, this, if_true]
  have hC : ∀ {τ}, 𝒟.t' ≤ τ → ∀ (d0 : ℝ) (E : CoarseRow m),
      (∃ b ∈ B, torusSiteDist m b (coarseTurn m E.1 E.2.2) + exa_e 𝒟 ≤ Rad) →
      𝒟.model.rowC m d0 τ V E = frobInner (𝒟.model.coarseStack m V E) (𝒟.model.coarseStack m V E) -
        frobNormSq (𝒟.model.coarseStack m V E) / 2 - frobNormSq (𝒟.model.coarseStack m V E) / 2 := by
    intro τ hτ d0 E hE
    unfold StepModel.rowC StepModel.rowEnergy
    rw [hζ hτ E hE]
    by_cases hi : (E.2.1 : ℕ) < 2
    · have := (exa_good_chord h𝒟 hgood hc0 E hi hE).trans hτ
      simp only [hi, if_true, this]
    · have := exa_good_mask h𝒟 hgood hτ E hE
      simp only [hi, if_false, this, if_true]
  refine ⟨fun E hE => ?_, fun d0 E hE => ?_, fun E _ hE => ?_⟩
  · rw [exa_id_cr, hζ hτ' E (hreg E hE), hζ hτ E (hreg E hE)]
  · rw [exa_id_cr, hC hτ' d0 E (hreg E hE), hC hτ d0 E (hreg E hE)]
  · rw [exa_id_cr]
    exact iff_of_true (exa_good_mask h𝒟 hgood hτ' E (hreg E hE)) (exa_good_mask h𝒟 hgood hτ E (hreg E hE))

end Good

end PCMMassGap
