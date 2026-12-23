-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitListsQuad30B
import Mathlib

/-!
# Section 3, the canonical orbit: values of packets, and the list of a quadratic list

`lst_evalQuad`: with affine trace zero and square symmetry the compensation of the packets drops out at every configuration.
`lst_quad_of_list`: the list of the value of a quadratic list has at most its norm and the same affine trace.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {σ A β : ℝ}

/-! ### 1. Packets -/

lemma lst_hasSum_congr {I E : Type} [AddCommMonoid E] [TopologicalSpace E] {f g : I → E} (h : ∀ i, f i = g i) {a : E} :
    HasSum f a ↔ HasSum g a := by rw [funext h]

/-- **Value of a list of packets** at a configuration. -/
theorem lst_evalQuad (hT : IsLieFrame M T) (hσ : 0 ≤ σ) (c : FullQuadCoeffSpace σ) (h0 : fullQuadRawAffineCoeff c = 0)
    (hsq : ∀ (g : Fin 8) (r s : LatticeSite), c.coeff (squareSym g r, squareSym g s) = c.coeff (r, s))
    (q : LatticeSite → M.G) :
    evalQuad T c (fun _ => True) q = lst_qval c fun y => relCoord M T q y.1 y.2 := by
  set Y : CLeg M.dim → ℝ := fun y => relCoord M T q y.1 y.2 with hYdef
  have hY : ∃ R : ℝ, ∀ y, |Y y| ≤ R := ⟨_, fun y => relCoord_bdd hT q y.1 y.2⟩
  have hs : Summable fun rs : LatticeSite × LatticeSite => c.coeff rs * ∑ a, Y (rs.1, a) * Y (rs.2, a) := by
    refine (summable_sum fun a (_ : a ∈ Finset.univ) => lst_qval_summable hσ c hY a).congr fun rs => ?_
    rw [Finset.mul_sum]
  let e : Fin 8 → LatticeSite × LatticeSite ≃ LatticeSite × LatticeSite := fun g => (tCE g).prodCongr (tCE g)
  have he : ∀ g rs, e g rs = (squareSym g rs.1, squareSym g rs.2) := fun g rs => by
    rw [squareSym_eq_tC, squareSym_eq_tC]; rfl
  have hsg : ∀ g, HasSum (fun rs : LatticeSite × LatticeSite => c.coeff rs *
      ∑ a, Y (squareSym g rs.1, a) * Y (squareSym g rs.2, a)) (lst_qval c Y) := fun g => by
    have h1 := (e g).hasSum_iff.mpr hs.hasSum
    refine (lst_hasSum_congr fun rs => ?_).mpr h1
    rw [Function.comp_apply, he, hsq g rs.1 rs.2]
  have hd : Summable fun rs => c.coeff rs * lst_dot rs := lst_dot_summable hσ c.summable
  have h2 : HasSum (fun rs : LatticeSite × LatticeSite => (1 / 8 : ℝ) * ∑ g : Fin 8, c.coeff rs *
      ∑ a, Y (squareSym g rs.1, a) * Y (squareSym g rs.2, a) - c.coeff rs * lst_dot rs * compS M T q)
      ((1 / 8 : ℝ) * ∑ _g : Fin 8, lst_qval c Y - (∑' rs, c.coeff rs * lst_dot rs) * compS M T q) :=
    ((hasSum_sum fun g (_ : g ∈ Finset.univ) => hsg g).mul_left _).sub (hd.hasSum.mul_right _)
  have h3 : ∑' rs, c.coeff rs * lst_dot rs = 0 := h0
  rw [h3, zero_mul, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc] at h2
  norm_num at h2
  rw [← h2.tsum_eq]
  unfold evalQuad
  refine tsum_congr fun rs => ?_
  simp only [ite_true]
  unfold quadPacket
  rw [← Finset.mul_sum]
  change c.coeff rs * ((1 / 8 : ℝ) * _ - lst_dot rs * compS M T q) = _
  simp only [hYdef]
  ring

/-! ### 2. The list of a quadratic list -/

lemma lst_qw_swap (r s : LatticeSite) : quadPacketWeight σ (s, r) = quadPacketWeight σ (r, s) := by
  rw [lst_qpw_eq, lst_qpw_eq]
  have h1 : lst_dot (s, r) = lst_dot (r, s) := by unfold lst_dot; push_cast; ring
  rw [h1, add_comm (latDist 0 s)]

lemma lst_bq_of_list (hσ : 0 ≤ σ) (hA : 0 ≤ A) (c c' : FullQuadCoeffSpace σ)
    (hc : ∀ S, ∑ rs ∈ S, pairNorm A (c.coeff rs, c'.coeff rs) * quadPacketWeight σ rs ≤ β) :
    LstBq σ A (M.dim * β) (lst_qval (M := M) c) (lst_qval c') := by
  have hβ : 0 ≤ β := by simpa using hc ∅
  have hw : ∀ rs : LatticeSite × LatticeSite, 0 ≤ quadPacketWeight σ rs := fun rs => (quadPacketWeight_pos σ rs).le
  refine lst_coef_norm (F := lst_qfam c c') (D := {2}) hA hσ (fun k hk => by rw [Finset.mem_singleton.mp hk]; norm_num)
    (lst_qfam_norm hσ hA hc) (fun _ _ => Finset.mem_singleton.mpr rfl) (fun Y hY => lst_qfam_ev hσ c c' hY.1)
    (W' := fun p : (Σ _a : Fin M.dim, LatticeSite × LatticeSite) => quadPacketWeight σ p.2) (lst_qw_pos σ) (fun p => hw _)
    (fun p => ?_) fun S => ?_
  · obtain ⟨⟨a, r, s⟩, e⟩ := p
    change Fin 2 ≃ Fin 2 at e
    change quadPacketWeight σ (([(r, a), (s, a)].get (e.symm 0) : CLeg M.dim).1, ([(r, a), (s, a)].get (e.symm 1) : CLeg M.dim).1) ≤
      quadPacketWeight σ (r, s)
    have h01 : e.symm 0 ≠ e.symm 1 := fun h => by simpa using e.symm.injective h
    generalize e.symm 0 = u at h01 ⊢
    generalize e.symm 1 = v at h01 ⊢
    fin_cases u <;> fin_cases v
    · exact absurd rfl h01
    · exact le_rfl
    · exact (lst_qw_swap r s).le
    · exact absurd rfl h01
  · refine sum_sigma_le_of_le (f := fun p : (Σ _a : Fin M.dim, LatticeSite × LatticeSite) =>
      pairNorm A (c.coeff p.2, c'.coeff p.2) * quadPacketWeight σ p.2) (b := fun _ => β)
      (fun p => mul_nonneg (pairNorm_nonneg hA _) (hw _)) (fun a S' => hc S') (fun S' => ?_) S
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by simpa using (Nat.cast_le (α := ℝ)).mpr S'.card_le_univ) hβ

/-- A field with two letters of the same color. -/
lemma lst_fld_two {d : ℕ} (r s : LatticeSite) (a : Fin d) (t : Fin 2 → ℝ) (p : LatticeSite) (b : Fin d) :
    lst_fld t ![(r, a), (s, a)] (p, b) = if a = b then (if p = r then t 0 else 0) + (if p = s then t 1 else 0) else 0 := by
  unfold lst_fld
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.injEq]
  by_cases hab : a = b
  · simp only [hab, and_true, ite_true, eq_comm (a := r), eq_comm (a := s)]
    split_ifs <;> simp
  · simp [hab]

/-- The value at a field with two letters of the same color. -/
lemma lst_qval_two (c : FullQuadCoeffSpace σ) (r s : LatticeSite) (a : Fin M.dim) (t : Fin 2 → ℝ) :
    lst_qval c (lst_fld t ![(r, a), (s, a)]) = t 0 * t 0 * c.coeff (r, r) + t 0 * t 1 * (c.coeff (r, s) + c.coeff (s, r)) +
      t 1 * t 1 * c.coeff (s, s) := by
  have h1 := lst_fld_two r s a t
  have h2 : ∀ pq : LatticeSite × LatticeSite, c.coeff pq * ∑ b, lst_fld t ![(r, a), (s, a)] (pq.1, b) *
      lst_fld t ![(r, a), (s, a)] (pq.2, b) =
        (if pq = (r, r) then t 0 * t 0 * c.coeff (r, r) else 0) + (if pq = (r, s) then t 0 * t 1 * c.coeff (r, s) else 0) +
        (if pq = (s, r) then t 0 * t 1 * c.coeff (s, r) else 0) + (if pq = (s, s) then t 1 * t 1 * c.coeff (s, s) else 0) := by
    rintro ⟨p, q⟩
    simp only [h1]
    rw [Finset.sum_eq_single a (fun b _ hb => by rw [ite_eq_right fun h => hb h.symm, zero_mul]) (by simp)]
    simp only [ite_true]
    have k : ∀ (x y : LatticeSite) (u : ℝ), (if (p, q) = (x, y) then u * c.coeff (x, y) else 0) =
        c.coeff (p, q) * (u * ((if p = x then 1 else 0) * (if q = y then 1 else 0))) := fun x y u => by
      by_cases hp : p = x
      · by_cases hq : q = y
        · rw [hp, hq]; simp [mul_comm]
        · simp [hq]
      · simp [hp]
    rw [k, k, k, k]
    have k2 : ∀ (x : LatticeSite) (z : LatticeSite) (u : ℝ), (if z = x then u else 0) = u * if z = x then 1 else 0 := fun x z u => by
      split_ifs <;> simp
    rw [k2 r p, k2 s p, k2 r q, k2 s q]
    ring
  unfold lst_qval
  simp only [h2]
  have h3 := (((hasSum_ite_eq (r, r) (t 0 * t 0 * c.coeff (r, r))).add (hasSum_ite_eq (r, s) (t 0 * t 1 * c.coeff (r, s)))).add
    (hasSum_ite_eq (s, r) (t 0 * t 1 * c.coeff (s, r)))).add (hasSum_ite_eq (s, s) (t 1 * t 1 * c.coeff (s, s)))
  rw [h3.tsum_eq]
  ring

/-- Polarization of a quadratic polynomial in two variables. -/
lemma lst_polar_two (α γ δ : ℝ) : ∑ k : Fin 2 → Fin 7, (∏ j, lst_w (k j)) *
    (lst_node (k 0) * lst_node (k 0) * α + lst_node (k 0) * lst_node (k 1) * γ + lst_node (k 1) * lst_node (k 1) * δ) = γ := by
  rw [← (finTwoArrowEquiv (Fin 7)).symm.sum_comp, Fintype.sum_prod_type]
  have h1 : ∀ i j : Fin 7, (∏ l, lst_w ((finTwoArrowEquiv (Fin 7)).symm (i, j) l)) *
      (lst_node ((finTwoArrowEquiv (Fin 7)).symm (i, j) 0) * lst_node ((finTwoArrowEquiv (Fin 7)).symm (i, j) 0) * α +
        lst_node ((finTwoArrowEquiv (Fin 7)).symm (i, j) 0) * lst_node ((finTwoArrowEquiv (Fin 7)).symm (i, j) 1) * γ +
        lst_node ((finTwoArrowEquiv (Fin 7)).symm (i, j) 1) * lst_node ((finTwoArrowEquiv (Fin 7)).symm (i, j) 1) * δ) =
      α * (lst_w i * lst_node i ^ 2) * (lst_w j * lst_node j ^ 0) + γ * (lst_w i * lst_node i ^ 1) * (lst_w j * lst_node j ^ 1) +
        δ * (lst_w i * lst_node i ^ 0) * (lst_w j * lst_node j ^ 2) := fun i j => by
    rw [Fin.prod_univ_two]
    change lst_w i * lst_w j * (lst_node i * lst_node i * α + lst_node i * lst_node j * γ + lst_node j * lst_node j * δ) = _
    ring
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [lst_moment 0 (by norm_num), lst_moment 1 (by norm_num), lst_moment 2 (by norm_num)]
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  rw [lst_moment 0 (by norm_num), lst_moment 1 (by norm_num), lst_moment 2 (by norm_num)]
  norm_num

lemma lst_raw_of_list (c : FullQuadCoeffSpace σ) (rs : LatticeSite × LatticeSite) :
    lst_raw M (lst_qval c) rs * lst_dot rs = (1 / 2 : ℝ) * (c.coeff rs * lst_dot rs + c.coeff rs.swap * lst_dot rs.swap) := by
  obtain ⟨r, s⟩ := rs
  have hsw : lst_dot (s, r) = lst_dot (r, s) := by unfold lst_dot; push_cast; ring
  change _ = (1 / 2 : ℝ) * (c.coeff (r, s) * lst_dot (r, s) + c.coeff (s, r) * lst_dot (s, r))
  rw [hsw]
  by_cases hrs : r ≠ 0 ∧ s ≠ 0
  · have h1 : ∀ a : Fin M.dim, lst_coef (lst_qval c) ![(r, a), (s, a)] = (1 / 2 : ℝ) * (c.coeff (r, s) + c.coeff (s, r)) := fun a => by
      unfold lst_coef
      rw [ite_eq_left (fun j => by fin_cases j; exacts [hrs.1, hrs.2])]
      simp only [lst_qval_two]
      rw [lst_polar_two]
      norm_num
    unfold lst_raw
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc ((M.dim : ℝ)⁻¹), inv_mul_cancel₀ (lst_dim_pos M).ne']
    ring
  · have h1 : lst_dot (r, s) = 0 := by
      rcases not_and_or.mp hrs with h | h
      · rw [not_not.mp h]; unfold lst_dot; simp
      · rw [not_not.mp h]; unfold lst_dot; simp
    rw [h1]; ring

lemma lst_aff_of_list (hσ : 0 ≤ σ) (c : FullQuadCoeffSpace σ) : lst_aff M (lst_qval c) = fullQuadRawAffineCoeff c := by
  unfold lst_aff
  simp only [lst_raw_of_list]
  have h1 : Summable fun rs => c.coeff rs * lst_dot rs := lst_dot_summable hσ c.summable
  have h2 : Summable fun rs : LatticeSite × LatticeSite => c.coeff rs.swap * lst_dot rs.swap :=
    (Equiv.prodComm LatticeSite LatticeSite).summable_iff.mpr h1
  have h3 : ∑' rs : LatticeSite × LatticeSite, c.coeff rs.swap * lst_dot rs.swap = ∑' rs, c.coeff rs * lst_dot rs :=
    (Equiv.prodComm LatticeSite LatticeSite).tsum_eq fun rs => c.coeff rs * lst_dot rs
  rw [tsum_mul_left, h1.tsum_add h2, h3]
  change _ = ∑' rs, c.coeff rs * lst_dot rs
  ring

/-- **The quadratic list of the value of a quadratic list** has at most its norm, and the same affine trace. -/
theorem lst_quad_of_list (hσ : 0 ≤ σ) (hA : 0 ≤ A) (c c' : FullQuadCoeffSpace σ)
    (hc : ∀ S, ∑ rs ∈ S, pairNorm A (c.coeff rs, c'.coeff rs) * quadPacketWeight σ rs ≤ β) :
    (∀ S, ∑ rs ∈ S, pairNorm A ((lst_quad M σ (lst_qval c)).coeff rs, (lst_quad M σ (lst_qval c')).coeff rs) *
      quadPacketWeight σ rs ≤ β) ∧ lst_aff M (lst_qval c) = fullQuadRawAffineCoeff c := by
  have h1 : LstBr σ A β (lst_qval (M := M) c) (lst_qval c') := by
    have h2 := (lst_bq_of_list (M := M) hσ hA c c' hc).raw hA
    rwa [← mul_assoc, inv_mul_cancel₀ (lst_dim_pos M).ne', one_mul] at h2
  refine ⟨fun S => ?_, lst_aff_of_list hσ c⟩
  rw [lst_quad_coeff_of (h1.summable hA).1, lst_quad_coeff_of (h1.summable hA).2]
  exact h1 S

end PCMMassGap
