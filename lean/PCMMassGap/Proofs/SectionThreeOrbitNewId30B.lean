-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitNewInv30B
public import PCMMassGap.Proofs.SectionThreeOrbitAlphaG130B
import Mathlib

/-!
# Section 3, the canonical orbit: the identity for the canonical step

`v1.tex` lines 1190-1225. At a bounded field that vanishes at the anchor the coefficients of the anchored logarithm equal constants plus
the coefficients of the right side with the new lists.

* `nid_tc_color`, `nid_tc_pack`, `nid_tc_kin`: the lowest Taylor coefficient of a new list is the functional from which the list is made.
* `nid_pk_one`: the coefficient of order one vanishes.
* `nxt_identity_proof`: the identity, order by order.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-! ### 1. Lowest coefficients -/

section Lead

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {σ ρ : ℝ} {n : ℕ}
  {P K : (CLeg M.dim → ℝ) → ℝ} {U : CLeg M.dim → ℝ}

/-- The lowest coefficient of the list of a polynomial is the polynomial. -/
lemma nid_tc_color (hT : IsLieFrame M T) (hσ : 0 ≤ σ) (hσρ : σ < ρ) (hn : n ≤ 6) (h : nid_R ρ n P) (hU : LstFld U) :
    (∀ j < n, tc (nxtC T (lst_color M n σ P)) j U = 0) ∧ tc (nxtC T (lst_color M n σ P)) n U = P U := by
  obtain ⟨B, P', h⟩ := h
  have h1 := tc_lead (hasT_color (T := T) hT hσ (lst_color M n σ P)) hn (leadC_smul _) (listC_lead hT hσ _) hU.1
  refine ⟨h1.1, h1.2.trans ?_⟩
  rw [leadC_zero _ hU.2]
  exact lst_val_self hσ hσρ le_rfl hn h hU

/-- With affine trace zero and square symmetry the leading part of a list of packets is its quadratic form. -/
lemma nid_leadQ (hσ : 0 ≤ σ) (c : FullQuadCoeffSpace σ) (h0 : fullQuadRawAffineCoeff c = 0)
    (hsq : ∀ (g : Fin 8) (r s : LatticeSite), c.coeff (squareSym g r, squareSym g s) = c.coeff (r, s))
    (hU : LstFld U) : leadQ c U = lst_qval c U := by
  have hs : Summable fun rs : LatticeSite × LatticeSite => c.coeff rs * ∑ a, U (rs.1, a) * U (rs.2, a) := by
    refine (summable_sum fun a (_ : a ∈ Finset.univ) => lst_qval_summable hσ c hU.1 a).congr fun rs => ?_
    rw [Finset.mul_sum]
  let e : Fin 8 → LatticeSite × LatticeSite ≃ LatticeSite × LatticeSite := fun g => (tCE g).prodCongr (tCE g)
  have he : ∀ g rs, e g rs = (squareSym g rs.1, squareSym g rs.2) := fun g rs => by
    rw [squareSym_eq_tC, squareSym_eq_tC]; rfl
  have hsg : ∀ g, HasSum (fun rs : LatticeSite × LatticeSite => c.coeff rs *
      ∑ a, U (squareSym g rs.1, a) * U (squareSym g rs.2, a)) (lst_qval c U) := fun g => by
    have h1 := (e g).hasSum_iff.mpr hs.hasSum
    refine (lst_hasSum_congr fun rs => ?_).mpr h1
    rw [Function.comp_apply, he, hsq g rs.1 rs.2]
  have hd : Summable fun rs => c.coeff rs * lst_dot rs := lst_dot_summable hσ c.summable
  set S : ℝ := (1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, ∑ a, dY U e a ^ 2 with hS
  have h2 : HasSum (fun rs : LatticeSite × LatticeSite => (1 / 8 : ℝ) * ∑ g : Fin 8, c.coeff rs *
      ∑ a, U (squareSym g rs.1, a) * U (squareSym g rs.2, a) - c.coeff rs * lst_dot rs * S)
      ((1 / 8 : ℝ) * ∑ _g : Fin 8, lst_qval c U - (∑' rs, c.coeff rs * lst_dot rs) * S) :=
    ((hasSum_sum fun g (_ : g ∈ Finset.univ) => hsg g).mul_left _).sub (hd.hasSum.mul_right _)
  have h3 : ∑' rs, c.coeff rs * lst_dot rs = 0 := h0
  rw [h3, zero_mul, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc] at h2
  norm_num at h2
  rw [← h2.tsum_eq]
  have hdY : ∀ z a, dY U z a = U (z, a) := fun z a => by
    have h4 : U ((0, 0), a) = 0 := hU.2 a
    unfold dY; rw [h4, sub_zero]
  unfold leadQ
  refine tsum_congr fun rs => ?_
  have h5 : dPacket U rs = (1 / 8 : ℝ) * ∑ g : Fin 8, ∑ a, U (squareSym g rs.1, a) * U (squareSym g rs.2, a) -
      lst_dot rs * S := by
    unfold dPacket
    rw [← hS]
    simp only [hdY]
    rfl
  rw [h5, ← Finset.mul_sum]
  ring

/-- The lowest coefficient of the packets of a polynomial. -/
lemma nid_tc_pack (hT : IsLieFrame M T) (hσ : 0 ≤ σ) (hσρ : σ < ρ) (h : nid_R ρ 2 P) (hP : LstInv T P)
    (hK : nid_R ρ 2 K) (hKi : LstInv T K) (hK1 : lst_aff M K = 1) (hU : LstFld U) :
    (∀ j < 2, tc (nxtQ T (lst_pack M σ K P)) j U = 0) ∧
      tc (nxtQ T (lst_pack M σ K P)) 2 U = P U - lst_aff M P * K U := by
  obtain ⟨B, P', h⟩ := h
  obtain ⟨B', K', hK⟩ := hK
  have hD := nid_sing (n := 2) (by norm_num)
  have h1 := tc_lead (hasT_quad (T := T) hT hσ (lst_pack M σ K P)) (by norm_num) (leadQ_smul _) (quadC_lead hT hσ _) hU.1
  refine ⟨h1.1, h1.2.trans ?_⟩
  rw [nid_leadQ hσ _ (lst_pack_trace hσ hσρ hD hD le_rfl le_rfl h hK hK1) (lst_pack_square hP hKi) hU]
  have h2 := (lst_quad_value hT hσ hσρ hD hD le_rfl le_rfl h hP hK hKi hU).2
  rw [lst_val_self hσ hσρ le_rfl (by norm_num) h hU, lst_val_self hσ hσρ le_rfl (by norm_num) hK hU] at h2
  linarith

/-- An invariant polynomial of degree one vanishes. -/
lemma nid_deg_one (hT : IsLieFrame M T) (hρ : 0 < ρ) (h : nid_R ρ 1 P) (hP : LstInv T P) (hU : LstFld U) : P U = 0 := by
  obtain ⟨B, P', h⟩ := h
  have hD := nid_sing (n := 1) (by norm_num)
  rw [← lst_val_self (σ := 0) le_rfl hρ le_rfl (by norm_num) h hU]
  exact lst_color_one hT le_rfl hρ hD le_rfl h hP U

end Lead

/-! ### 2. The kinetic energy and the parts of the right side -/

section Rhs

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ : ℝ} {U : CLeg M.dim → ℝ} {j : ℕ}

omit [NeZero L] in
lemma nid_leadK (h : ℕ) (Y : CLeg M.dim → ℝ) : leadK fam h Y = lst_kin M fam (h + 1) Y := by
  have h1 : ∀ x : ℝ, (StepModel.rowWeight * x) ^ 2 = 1 / 8 * x ^ 2 := fun x => by
    rw [mul_pow, sq StepModel.rowWeight, rowWeight_sq]
  unfold leadK lst_kin lRow
  simp only [h1, ← Finset.mul_sum]
  ring

/-- The lowest coefficient of the kinetic energy. -/
lemma nid_tc_kin (H : StepCtx M T L fam spec τ) (h : ℕ) (hU : LstFld U) :
    (∀ j < 2, tc (orbKin fam h T) j U = 0) ∧ tc (orbKin fam h T) 2 U = lst_kin M fam (h + 1) U := by
  have h1 := tc_lead (hasT_kin H h) (by norm_num) (leadK_smul h) (kinC_lead H.frame h) hU.1
  exact ⟨h1.1, h1.2.trans (nid_leadK h U)⟩

lemma nid_tc_eC (hT : IsLieFrame M T) (hσ : 0 ≤ σ) (l : CanonLists M σ) (hU : ∃ R : ℝ, ∀ y, |U y| ≤ R) (hj : j ≤ 6) :
    tc (eC T l) j U = tc (nxtC T l.P4) j U + tc (nxtC T l.P5) j U + tc (nxtC T l.P6) j U := by
  have h1 := tc_add ((hasT_color hT hσ l.P4).add (hasT_color hT hσ l.P5)) (hasT_color hT hσ l.P6) hU hj
  have h2 := tc_add (hasT_color hT hσ l.P4) (hasT_color hT hσ l.P5) hU hj
  exact h1.trans (congrArg (· + _) h2)

lemma nid_tc_ke (H : StepCtx M T L fam spec τ) (hσ : 0 ≤ σ) (h : ℕ) (l : CanonLists M σ) (α : ℝ)
    (hU : ∃ R : ℝ, ∀ y, |U y| ≤ R) (hj : j ≤ 6) : tc (fun Y => α * (orbKin fam h T Y + eC T l Y)) j U =
      α * (tc (orbKin fam h T) j U + tc (eC T l) j U) :=
  (tc_smul α ((hasT_kin H h).add (hasT_eC H.frame hσ l)) hU hj).trans
    (congrArg (α * ·) (tc_add (hasT_kin H h) (hasT_eC H.frame hσ l) hU hj))

lemma nid_tc_iC (H : StepCtx M T L fam spec τ) (hσ : 0 ≤ σ) (h : ℕ) (l : CanonLists M σ) (α : ℝ)
    (hU : ∃ R : ℝ, ∀ y, |U y| ≤ R) (hj : j ≤ 6) : tc (iC fam h T l α) j U =
      tc (nxtQ T l.I2) j U + tc (nxtC T l.I3) j U + tc (nxtC T l.I4) j U +
        α * (tc (orbKin fam h T) j U + tc (eC T l) j U) := by
  have hT := H.frame
  have h1 := tc_add (((hasT_quad hT hσ l.I2).add (hasT_color hT hσ l.I3)).add (hasT_color hT hσ l.I4))
    (((hasT_kin H h).add (hasT_eC hT hσ l)).smul α) hU hj
  have h2 := tc_add ((hasT_quad hT hσ l.I2).add (hasT_color hT hσ l.I3)) (hasT_color hT hσ l.I4) hU hj
  have h3 := tc_add (hasT_quad hT hσ l.I2) (hasT_color hT hσ l.I3) hU hj
  exact h1.trans (congrArg₂ (· + ·) (h2.trans (congrArg (· + _) h3)) (nid_tc_ke H hσ h l α hU hj))

lemma nid_tc_jC (H : StepCtx M T L fam spec τ) (hσ : 0 ≤ σ) (h : ℕ) (l : CanonLists M σ) (κ : ℝ)
    (hU : ∃ R : ℝ, ∀ y, |U y| ≤ R) (hj : j ≤ 6) : tc (jC fam h T l κ) j U =
      tc (nxtQ T l.J2) j U + κ * (tc (orbKin fam h T) j U + tc (eC T l) j U) := by
  have hT := H.frame
  have h1 := tc_add (hasT_quad hT hσ l.J2) (((hasT_kin H h).add (hasT_eC hT hσ l)).smul κ) hU hj
  exact h1.trans (congrArg (_ + ·) (nid_tc_ke H hσ h l κ hU hj))

/-! ### 3. Order one -/

/-- **The coefficient of order one vanishes.** -/
theorem nid_pk_one (H : TorCtx M T L fam spec τ) (hσ0 : 0 < σ) (hσ : 7 * τ ≤ σ * L) (h : ℕ) {l : CanonLists M σ}
    (hl : l.IsInvariant T) (hU : ∃ R : ℝ, ∀ y, |U y| ≤ R) : Pk T fam spec τ h l 1 U = 0 := by
  obtain ⟨B, r, hB, hr, _, hV⟩ := chV_spec H.toStepCtx hσ h l
  obtain ⟨R, hR⟩ := hU
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR (0, ⟨0, M.dim_pos⟩))
  have hR1 : 1 ≤ R + 1 := by linarith
  have h1 : Pk T fam spec τ h l 1 U = Pk T fam spec τ h l 1 fun _ => 0 := by
    refine kFam_limit (s := DI.diag L h l) hB H hV 1 hR1 (Y := fun _ => 0) (Y' := U)
      (Yn := fun n => restr (n + 4) fun _ => 0) (Yn' := fun n => restr (n + 4) U) (fun n x a => ?_) (fun n x a => ?_)
      (fun y => ?_) (fun y => ?_) fun n => ?_
    · change |(0 : ℝ)| ≤ _
      rw [abs_zero]; linarith
    · exact (hR _).trans (by linarith)
    · exact (yFld_restr (fun _ => 0) y.1).mono fun n hn => hn y.2
    · exact (yFld_restr U y.1).mono fun n hn => hn y.2
    · rw [alp_first H hσ0 hB hr hV hl (n + 4), alp_first H hσ0 hB hr hV hl (n + 4)]
  rw [h1, pk_eq_sum H.toStepCtx hσ h l 1 ⟨0, fun y => by simp⟩]
  refine Finset.sum_eq_zero fun d _ => ?_
  by_cases hd : d = 0
  · rw [hd]; exact pkd_parity H.toStepCtx hσ h l (by norm_num) _
  · have h2 := pkd_smul (T := T) (fam := fam) (spec := spec) (τ := τ) h l 1 d 0 fun _ => 0
    simpa only [zero_mul, zero_pow hd] using h2

/-! ### 4. The identity -/

set_option maxHeartbeats 800000 in
/-- **The coefficients are constants plus the right side.** -/
theorem nxt_identity_proof (H : TorCtx M T L fam spec τ) (hσ0 : 0 < σ) (hστ : 200000 * σ ≤ τ) (hσ : 7 * τ ≤ σ * L) (h : ℕ)
    {l : CanonLists M σ} (hl : l.IsInvariant T) {U : CLeg M.dim → ℝ} (hU : ∃ R : ℝ, ∀ y, |U y| ≤ R)
    (h0 : ∀ a, U ((0, 0), a) = 0) (j : Fin 4) :
    Pk T fam spec τ h l ((j : ℕ) + 1) U = Pkd T fam spec τ h l ((j : ℕ) + 1) 0 U +
      rhsC fam h T (nxt T fam spec τ h l) (nxtA T fam spec τ h l) (nxtK T fam spec τ h l) j U := by
  have hT := H.frame
  have H' := H.toStepCtx
  have hF : LstFld U := ⟨hU, h0⟩
  obtain ⟨r5, r3, r6, r4⟩ := nid_reps (T := T) H' hσ0 hστ hσ h l
  have p := fun k d => nid_R_pkd (T := T) (ρ := 1000 * σ) H' hσ (by positivity) (by linarith) h l k d
  have i := fun {k d : ℕ} (hd : d ≤ k + 2) => nid_inv_pkd (T := T) H hσ h hl hd
  have hK : nid_R (1000 * σ) 2 (lst_kin M fam (h + 1)) := nid_R_mono (nid_R_lkin H' (h + 1)) (by linarith)
  have hKi : LstInv T (lst_kin M fam (h + 1)) := lst_inv_kin hT (h + 1)
  have hK1 := lst_aff_kin H' (h + 1)
  -- the lowest coefficients
  obtain ⟨a4, b4⟩ := nid_tc_color hT hσ0.le (by linarith) (by norm_num) (p 2 4) hF
  obtain ⟨a5, b5⟩ := nid_tc_color hT hσ0.le (by linarith) (by norm_num) r5 hF
  obtain ⟨a6, b6⟩ := nid_tc_color hT hσ0.le (by linarith) le_rfl r6 hF
  obtain ⟨a3, b3⟩ := nid_tc_color hT hσ0.le (by linarith) (by norm_num) r3 hF
  obtain ⟨c4, d4⟩ := nid_tc_color hT hσ0.le (by linarith) (by norm_num) r4 hF
  obtain ⟨a2, b2⟩ := nid_tc_pack hT hσ0.le (by linarith) (p 2 2) (i (by norm_num)) hK hKi hK1 hF
  obtain ⟨c2, d2⟩ := nid_tc_pack hT hσ0.le (by linarith) (p 4 2) (i (by norm_num)) hK hKi hK1 hF
  obtain ⟨ak, bk⟩ := nid_tc_kin H' h hF
  -- names of the lists
  change ∀ j < 4, tc (nxtC T (nxtP4 T fam spec τ h l)) j U = 0 at a4
  change tc (nxtC T (nxtP4 T fam spec τ h l)) 4 U = _ at b4
  change ∀ j < 5, tc (nxtC T (nxtP5 T fam spec τ h l)) j U = 0 at a5
  change tc (nxtC T (nxtP5 T fam spec τ h l)) 5 U = _ at b5
  change ∀ j < 6, tc (nxtC T (nxtP6 T fam spec τ h l)) j U = 0 at a6
  change tc (nxtC T (nxtP6 T fam spec τ h l)) 6 U = _ at b6
  change ∀ j < 3, tc (nxtC T (nxtI3 T fam spec τ h l)) j U = 0 at a3
  change tc (nxtC T (nxtI3 T fam spec τ h l)) 3 U = _ at b3
  change ∀ j < 4, tc (nxtC T (nxtI4 T fam spec τ h l)) j U = 0 at c4
  change tc (nxtC T (nxtI4 T fam spec τ h l)) 4 U = _ at d4
  change ∀ j < 2, tc (nxtQ T (nxtI2 T fam spec τ h l)) j U = 0 at a2
  change tc (nxtQ T (nxtI2 T fam spec τ h l)) 2 U = Pkd T fam spec τ h l 2 2 U -
    nxtA T fam spec τ h l * lst_kin M fam (h + 1) U at b2
  change ∀ j < 2, tc (nxtQ T (nxtJ2 T fam spec τ h l)) j U = 0 at c2
  change tc (nxtQ T (nxtJ2 T fam spec τ h l)) 2 U = Pkd T fam spec τ h l 4 2 U -
    nxtK T fam spec τ h l * lst_kin M fam (h + 1) U at d2
  -- the parts of the right side
  set l' := nxt T fam spec τ h l with hl'
  set α := nxtA T fam spec τ h l with hα
  set κ := nxtK T fam spec τ h l with hκ
  have E : ∀ {j : ℕ}, j ≤ 6 → tc (eC T l') j U = tc (nxtC T (nxtP4 T fam spec τ h l)) j U +
      tc (nxtC T (nxtP5 T fam spec τ h l)) j U + tc (nxtC T (nxtP6 T fam spec τ h l)) j U := fun hj =>
    nid_tc_eC hT hσ0.le l' hU hj
  have I : ∀ {j : ℕ}, j ≤ 6 → tc (iC fam h T l' α) j U = tc (nxtQ T (nxtI2 T fam spec τ h l)) j U +
      tc (nxtC T (nxtI3 T fam spec τ h l)) j U + tc (nxtC T (nxtI4 T fam spec τ h l)) j U +
        α * (tc (orbKin fam h T) j U + tc (eC T l') j U) := fun hj => nid_tc_iC H' hσ0.le h l' α hU hj
  have J : ∀ {j : ℕ}, j ≤ 6 → tc (jC fam h T l' κ) j U = tc (nxtQ T (nxtJ2 T fam spec τ h l)) j U +
        κ * (tc (orbKin fam h T) j U + tc (eC T l') j U) := fun hj => nid_tc_jC H' hσ0.le h l' κ hU hj
  have E1 : tc (eC T l') 1 U = 0 := tc_eC_low hT hσ0.le l' hU 1 (by norm_num)
  have E2 : tc (eC T l') 2 U = 0 := tc_eC_low hT hσ0.le l' hU 2 (by norm_num)
  have E3 : tc (eC T l') 3 U = 0 := tc_eC_low hT hσ0.le l' hU 3 (by norm_num)
  have E4 : tc (eC T l') 4 U = tc (nxtC T (nxtP4 T fam spec τ h l)) 4 U := by
    rw [E (by norm_num), a5 4 (by norm_num), a6 4 (by norm_num)]; ring
  have z := fun {k d : ℕ} (hd : d % 2 ≠ k % 2) => pkd_parity (T := T) (fam := fam) (spec := spec) H' hσ h l hd U
  match j with
  | 0 =>
    change Pk T fam spec τ h l 1 U = Pkd T fam spec τ h l 1 0 U + (tc (eC T l') 3 U + tc (iC fam h T l' α) 1 U + 0)
    rw [nid_pk_one H hσ0 hσ h hl hU, z (by norm_num), E3, I (by norm_num), a2 1 (by norm_num), a3 1 (by norm_num),
      c4 1 (by norm_num), ak 1 (by norm_num), E1]
    ring
  | 1 =>
    change Pk T fam spec τ h l 2 U = Pkd T fam spec τ h l 2 0 U +
      (tc (eC T l') 4 U + tc (iC fam h T l' α) 2 U + tc (jC fam h T l' κ) 0 U)
    rw [pk_eq_sum H' hσ h l 2 hU, tc_const (hasT_jC H' hσ0.le h l' κ) (jC_zero h l' κ) hU, E4, I (by norm_num), b2, b4,
      a3 2 (by norm_num), c4 2 (by norm_num), bk, E2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [z (d := 1) (by norm_num), z (d := 3) (by norm_num)]
    ring
  | 2 =>
    change Pk T fam spec τ h l 3 U = Pkd T fam spec τ h l 3 0 U +
      (tc (eC T l') 5 U + tc (iC fam h T l' α) 3 U + tc (jC fam h T l' κ) 1 U)
    have h31 : Pkd T fam spec τ h l 3 1 U = 0 := nid_deg_one hT (by positivity) (p 3 1) (i (by norm_num)) hF
    rw [pk_eq_sum H' hσ h l 3 hU, E (by norm_num), I (by norm_num), J (by norm_num), b5, a6 5 (by norm_num), b3,
      c4 3 (by norm_num), E3, c2 1 (by norm_num), ak 1 (by norm_num), E1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [h31, z (d := 2) (by norm_num), z (d := 4) (by norm_num)]
    unfold nxtR5 nxtR3
    ring
  | 3 =>
    change Pk T fam spec τ h l 4 U = Pkd T fam spec τ h l 4 0 U +
      (tc (eC T l') 6 U + tc (iC fam h T l' α) 4 U + tc (jC fam h T l' κ) 2 U)
    rw [pk_eq_sum H' hσ h l 4 hU, E (j := 6) le_rfl, I (by norm_num), J (by norm_num), b6, d4, E4, E2, d2, bk]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [z (d := 1) (by norm_num), z (d := 3) (by norm_num), z (d := 5) (by norm_num)]
    unfold nxtR6 nxtR4
    ring

end Rhs

end PCMMassGap
