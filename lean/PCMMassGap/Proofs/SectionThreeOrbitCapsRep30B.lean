-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitNewDef30B
import Mathlib

/-!
# Section 3, the canonical orbit: uniform representations of the slot functionals

`v1.tex` lines 1190-1225. `nca_Rep M L σ β ρ P P'` says that the functionals `P x`, `P' x` have one representation in the pair norm for each pair
of depths `x : DI M L σ β`, with the same constant for all `x`. This property is stable under sums, under products with pairs of numbers, and
under the step from a functional to its list and to a Taylor coefficient of this list.

* `nca_pkd`: the homogeneous parts `Pkd` of the coefficients of the anchored logarithm.
* `nca_color`, `nca_pack`, `nca_kin`: Taylor coefficients of new lists and of the kinetic energy.
* `nca_aff`: the affine trace is bounded in the pair norm.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

section Rep

/-- **Uniform representation** over all pairs of depths with lists bounded by `β`. -/
def nca_Rep (M : PCMGroupRep) (L : ℕ) (σ β ρ : ℝ) (P P' : DI M L σ β → (CLeg M.dim → ℝ) → ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ x : DI M L σ β, LstRep (Finset.range 7) x.A ρ B (P x) (P' x)

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ}
  {σ β ρ ρ₁ : ℝ} {P P' Q Q' : DI M L σ β → (CLeg M.dim → ℝ) → ℝ}

lemma nca_deg : ∀ n ∈ Finset.range 7, n ≤ 6 := fun n hn => by have := Finset.mem_range.mp hn; omega

/-! ### 1. Rules -/

lemma nca_mono (h : nca_Rep M L σ β ρ₁ P P') (hρ : ρ ≤ ρ₁) : nca_Rep M L σ β ρ P P' := by
  obtain ⟨B, hB, h1⟩ := h
  exact ⟨B, hB, fun x => lst_rep_mono x.hA (h1 x) (Finset.Subset.refl _) hρ le_rfl⟩

lemma nca_add (hρ : 0 ≤ ρ) (h : nca_Rep M L σ β ρ P P') (h' : nca_Rep M L σ β ρ Q Q') :
    nca_Rep M L σ β ρ (fun x Y => P x Y + Q x Y) fun x Y => P' x Y + Q' x Y := by
  obtain ⟨B, hB, h1⟩ := h
  obtain ⟨B', hB', h2⟩ := h'
  refine ⟨B + B', add_nonneg hB hB', fun x => ?_⟩
  have h3 := lst_rep_add x.hA hρ nca_deg nca_deg (h1 x) (h2 x)
  rwa [Finset.union_self] at h3

lemma nca_sub (hρ : 0 ≤ ρ) (h : nca_Rep M L σ β ρ P P') (h' : nca_Rep M L σ β ρ Q Q') :
    nca_Rep M L σ β ρ (fun x Y => P x Y - Q x Y) fun x Y => P' x Y - Q' x Y := by
  obtain ⟨B, hB, h1⟩ := h
  obtain ⟨B', hB', h2⟩ := h'
  refine ⟨B + B', add_nonneg hB hB', fun x => ?_⟩
  have h3 := lst_rep_sub x.hA hρ nca_deg nca_deg (h1 x) (h2 x)
  rwa [Finset.union_self] at h3

/-- Product with a pair of numbers that is bounded in the pair norm. -/
lemma nca_smul (hρ : 0 ≤ ρ) {a a' : DI M L σ β → ℝ} (ha : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : DI M L σ β, pairNorm x.A (a x, a' x) ≤ C)
    (h : nca_Rep M L σ β ρ P P') : nca_Rep M L σ β ρ (fun x Y => a x * P x Y) fun x Y => a' x * P' x Y := by
  obtain ⟨C, hC, ha⟩ := ha
  obtain ⟨B, hB, h1⟩ := h
  exact ⟨C * B, mul_nonneg hC hB, fun x => lst_rep_smul x.hA hρ nca_deg (h1 x) _ _ (ha x)⟩

/-- **The affine trace** is bounded in the pair norm. -/
lemma nca_aff (hρ : 0 < ρ) (h : nca_Rep M L σ β ρ P P') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : DI M L σ β, pairNorm x.A (lst_aff M (P x), lst_aff M (P' x)) ≤ C := by
  obtain ⟨B, hB, h1⟩ := h
  obtain ⟨C, hC, h2⟩ := lst_quad_norm (σ := 0) (ρ := ρ) le_rfl hρ
  exact ⟨C * B, by positivity, fun x => (h2 M _ nca_deg x.A B x.hA _ _ (h1 x)).2.1⟩

/-- An expansion of a pair of functions represents their Taylor coefficients. -/
lemma nca_tay {A r B : ℝ} (hρ : 0 ≤ ρ) (hr : 0 < r) (hr1 : r ≤ 1) {G G' : (CLeg M.dim → ℝ) → ℝ} (hG : HasT G) (hG' : HasT G')
    (h : Tay A (cwt ρ) 6 r B fun Y => (G Y, G' Y)) {j : ℕ} (hj : j ≤ 6) :
    LstRep (Finset.range 7) A ρ B (tc G j) (tc G' j) := by
  obtain ⟨F, hF⟩ := h
  refine ⟨F j, hF.norm j hj, fun i _ => ?_, fun Y hY => ?_⟩
  · rw [hF.homog j i]; exact Finset.mem_range.mpr (by omega)
  · exact Prod.ext
      (tc_eq hF (fun y => one_le_cwt hρ y) hr hr1 (LinearMap.fst ℝ ℝ ℝ) abs_fst_le hG (fun _ => rfl) hY.1 hj)
      (tc_eq hF (fun y => one_le_cwt hρ y) hr hr1 (LinearMap.snd ℝ ℝ ℝ) abs_snd_le hG' (fun _ => rfl) hY.1 hj)

/-! ### 2. Taylor coefficients of new lists -/

lemma nca_wt (a : ℝ) {n : ℕ} (r : Fin n → LatticeSite) (ha : 0 ≤ a) :
    Real.exp (a * rLen r) ≤ pathWeight a (pathParam r) := by
  have h0 := rLen_nonneg r
  unfold pathWeight
  rw [pathParam_eq]
  refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) ha)).trans
    (le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ (by linarith)))

/-- **Taylor coefficients of a new color list.** The rate falls by a factor larger than seven. -/
lemma nca_color (hT : IsLieFrame M T) (hσ : 0 ≤ σ) (hσρ : σ < ρ₁) (hρ : 0 ≤ ρ) (hρ₁ : 7 * ρ < ρ₁)
    (h : nca_Rep M L σ β ρ₁ P P') (n : ℕ) {j : ℕ} (hj : j ≤ 6) :
    nca_Rep M L σ β ρ (fun x => tc (nxtC T (lst_color M n σ (P x))) j) fun x => tc (nxtC T (lst_color M n σ (P' x))) j := by
  obtain ⟨B, hB, h1⟩ := h
  have hρ7 : 0 ≤ 7 * ρ := by positivity
  obtain ⟨B', r, hB', hr, hr1, h2⟩ := uListC (T := T) (σ := σ) (β := lst_C (7 * ρ) ρ₁ * B) (ρ₁ := 7 * ρ) hT hρ le_rfl n
  refine ⟨B', hB', fun x => ?_⟩
  have e1 := lst_bd_of_rep hσ hσρ nca_deg x.hA (h1 x) n
  have e2 := lst_bd_of_rep hρ7 hρ₁ nca_deg x.hA (h1 x) n
  let c : CI M n σ (lst_C (7 * ρ) ρ₁ * B) (7 * ρ) := ⟨x.A, x.hA, lst_color M n σ (P x), lst_color M n σ (P' x), fun S => by
    refine le_trans (Finset.sum_le_sum fun p _ => ?_) (e2.sum_let S)
    rw [lst_color_coeff_of (e1.summable x.hA).1, lst_color_coeff_of (e1.summable x.hA).2]
    exact mul_le_mul_of_nonneg_left (nca_wt _ p.2 hρ7) (pairNorm_nonneg x.hA _)⟩
  exact nca_tay hρ hr hr1 (hasT_color hT hσ (lst_color M n σ (P x))) (hasT_color hT hσ (lst_color M n σ (P' x))) (h2 c) hj

lemma nca_wq (a : ℝ) (p : LatticeSite × LatticeSite) :
    (1 + |dotP p|) * Real.exp (a * (pLen p + 1)) ≤ 2 * quadPacketWeight a p := by
  have h0 := pLen_nonneg p
  have h1 : |dotP p| ≤ (2 + pLen p) ^ 2 := by
    have h2 := lst_abs_dot_le p
    rw [latDist_symm_oc 0 p.1, latDist_symm_oc 0 p.2] at h2
    exact h2
  have h3 : pathWeight a (1 + pLen p) ≤ quadPacketWeight a p := by
    rw [lst_qpw_eq, latDist_symm_oc 0 p.1, latDist_symm_oc 0 p.2]
    exact le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (pathWeight_pos (by norm_num)).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 zero_le_two)
  unfold pathWeight
  rw [show a * (pLen p + 1) = a * (1 + pLen p) by ring, show (1 : ℝ) + (1 + pLen p) = 2 + pLen p by ring]
  have h4 : 1 + |dotP p| ≤ 2 * (2 + pLen p) ^ 2 := by nlinarith
  calc _ ≤ 2 * (2 + pLen p) ^ 2 * Real.exp (a * (1 + pLen p)) := mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = _ := by ring

/-- **Taylor coefficients of a new list of packets.** -/
lemma nca_pack (hT : IsLieFrame M T) (hσ : 0 ≤ σ) (hσρ : σ < ρ₁) (hρ : 0 ≤ ρ) (hρ₁ : 7 * ρ < ρ₁)
    (h : nca_Rep M L σ β ρ₁ P P') (hK : nca_Rep M L σ β ρ₁ Q Q') {j : ℕ} (hj : j ≤ 6) :
    nca_Rep M L σ β ρ (fun x => tc (nxtQ T (lst_pack M σ (Q x) (P x))) j)
      fun x => tc (nxtQ T (lst_pack M σ (Q' x) (P' x))) j := by
  obtain ⟨B, hB, h1⟩ := h
  obtain ⟨Bk, hBk, hk⟩ := hK
  have hρ7 : 0 ≤ 7 * ρ := by positivity
  obtain ⟨C, hC, hq⟩ := lst_quad_norm hρ7 hρ₁
  obtain ⟨B', r, hB', hr, hr1, h2⟩ := uQuadC (T := T) (σ := σ) (β := 2 * (C * B * (1 + C * Bk))) (ρ₁ := 7 * ρ) hT hρ le_rfl
  refine ⟨B', hB', fun x => ?_⟩
  have e1 := (lst_br_of_rep hσ hσρ nca_deg x.hA (h1 x)).summable x.hA
  have e2 := (lst_br_of_rep hρ7 hρ₁ nca_deg x.hA (h1 x)).summable x.hA
  have k1 := (lst_br_of_rep hσ hσρ nca_deg x.hA (hk x)).summable x.hA
  have k2 := (lst_br_of_rep hρ7 hρ₁ nca_deg x.hA (hk x)).summable x.hA
  have hcap := (hq M _ nca_deg x.A B x.hA _ _ (h1 x)).2.2 _ nca_deg Bk _ _ (hk x)
  let c : QI σ (2 * (C * B * (1 + C * Bk))) (7 * ρ) :=
    ⟨x.A, x.hA, lst_pack M σ (Q x) (P x), lst_pack M σ (Q' x) (P' x), fun S => by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hcap S) zero_le_two)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [lst_pack_coeff e1.1 k1.1, lst_pack_coeff e1.2 k1.2, lst_pack_coeff e2.1 k2.1, lst_pack_coeff e2.2 k2.2]
      rw [mul_left_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (nca_wq _ p) (pairNorm_nonneg x.hA _)⟩
  exact nca_tay hρ hr hr1 (hasT_quad hT hσ (lst_pack M σ (Q x) (P x))) (hasT_quad hT hσ (lst_pack M σ (Q' x) (P' x))) (h2 c) hj

end Rep

/-! ### 3. The kinetic energy and the coefficients of the logarithm -/

section Model

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ β ρ : ℝ}

/-- Taylor coefficients of the kinetic energy. -/
lemma nca_kin (H : StepCtx M T L fam spec τ) (hρ : 0 ≤ ρ) (hρτ : ρ ≤ τ) {j : ℕ} (hj : j ≤ 6) :
    nca_Rep M L σ β ρ (fun x => tc (orbKin fam x.h T) j) fun x => tc (orbKin fam (x.h + 1) T) j := by
  obtain ⟨B, r, hB, hr, hr1, h1⟩ := uKinC H hρ hρτ
  refine ⟨B, hB, fun x => ?_⟩
  have hh := x.hist2
  push_cast at hh
  exact nca_tay hρ hr hr1 (hasT_kin H x.h) (hasT_kin H (x.h + 1)) (h1 ⟨x.h, x.A, x.hA, hh⟩) hj

/-- The quadratic form of the kinetic energy of the next depth. -/
lemma nca_lkin (H : StepCtx M T L fam spec τ) (hρτ : ρ ≤ τ) :
    nca_Rep M L σ β ρ (fun x => lst_kin M fam (x.h + 1)) fun x => lst_kin M fam (x.h + 1 + 1) := by
  obtain ⟨B, hB, h1⟩ := lst_rep_kin (M := M) H
  exact ⟨B, hB, fun x => lst_rep_mono x.hA (h1 (x.h + 1) x.A x.hA x.hist2)
    (fun n hn => by rw [Finset.mem_singleton.mp hn]; exact Finset.mem_range.mpr (by norm_num)) hρτ le_rfl⟩

/-- **The homogeneous parts of the coefficients.** -/
lemma nca_pkd (H : TorCtx M T L fam spec τ) (hσL : 7 * τ ≤ σ * L) (hρ : 0 ≤ ρ) (hρτ : 192 * ρ < τ) (k : ℕ) {d : ℕ}
    (hd : d ≤ k + 2) (hd6 : d ≤ 6) :
    nca_Rep M L σ β ρ (fun x => Pkd T fam spec τ x.h x.l k d) fun x => Pkd T fam spec τ (x.h + 1) x.l' k d := by
  obtain ⟨B, r, hB, hr, hr1, h1⟩ := exists_vertexOrders (σ := σ) (β := β) H.toStepCtx hσL
  obtain ⟨B', hB', h2⟩ := exists_kFam_norm (σ := σ) (β := β) H.toStepCtx (B := B) hρ hρτ
  refine ⟨B', hB', fun x => ?_⟩
  obtain ⟨V, hV⟩ := h1 x
  refine ⟨(kFam L (planeCov fam x.h) V k).degF d,
    Fam.degF_normLe (h2 x V hV.norm (fun j i => by have := (hV.len j i).1; omega) k) d, fun i _ => ?_, fun Y hY => ?_⟩
  · rw [Fam.degF_homog _ d i]; exact Finset.mem_range.mpr (by omega)
  · exact Prod.ext (pkd_fst H hσL hB hr hV k hd hY.1) (pkd_snd H hσL hB hr hV k hd hY.1)

end Model

end PCMMassGap
