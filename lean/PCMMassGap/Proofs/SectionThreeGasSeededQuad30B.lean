-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededEnv30B
import Mathlib

/-!
# Section 3, families with seeds: derivatives of the quadratic letters

The envelope of a quadratic letter depends on the number of its sites, so no part of it may be lost. The bound of the letter for all
fields gives the bound of its quadratic form (`see_quad_small`), and then every derivative keeps this small factor.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical

/-! ### 1. A quadratic form from the bound of its exponential -/

lemma see_abs_of_exp {x δ : ℝ} (h : |Real.exp x - 1| ≤ δ) (hδ : δ ≤ 1 / 2) : |x| ≤ 2 * δ := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have h3 := Real.add_one_le_exp x
  have h4 : 1 / 2 ≤ Real.exp x := by linarith
  have h5 := Real.add_one_le_exp (-x)
  have h6 : Real.exp (-x) ≤ 1 + 2 * δ := by
    have h7 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    have h8 : 0 < Real.exp (-x) := Real.exp_pos _
    nlinarith
  rw [abs_le]; constructor <;> linarith

/-- If `exp q - 1` is small up to a growth factor in the seminorm `N`, then the quadratic form `q` is small in `N`. -/
lemma see_quad_small {E : Type*} [AddCommGroup E] [Module ℝ E] {q N : E → ℝ} {ε κ : ℝ} (hq : ∀ (c : ℝ) z, q (c • z) = c ^ 2 * q z)
    (hN : ∀ (c : ℝ) z, N (c • z) = c ^ 2 * N z) (hN0 : ∀ z, 0 ≤ N z) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 8) (hκ : κ ≤ 1 / 2)
    (h : ∀ z, |Real.exp (q z) - 1| ≤ ε * Real.exp (κ * N z)) (z : E) : |q z| ≤ 4 * ε * N z := by
  have he : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rcases (hN0 z).eq_or_lt with h0 | h0
  · -- the seminorm vanishes, so all multiples are bounded
    rw [← h0, mul_zero]
    refine le_of_eq (abs_eq_zero.mpr ?_)
    by_contra hne
    have h1 : ∀ c : ℝ, c ^ 2 * |q z| ≤ 1 := by
      intro c
      have h2 := h (c • z)
      rw [hq, hN, ← h0, mul_zero, mul_zero, Real.exp_zero, mul_one] at h2
      have h3 := see_abs_of_exp h2 (by linarith)
      rw [abs_mul, abs_of_nonneg (sq_nonneg c)] at h3
      linarith
    have h4 : 0 < |q z| := abs_pos.mpr hne
    have h5 := h1 (1 + |q z|⁻¹)
    have h6 : 0 < |q z|⁻¹ := inv_pos.mpr h4
    have h7 : |q z|⁻¹ * |q z| = 1 := inv_mul_cancel₀ h4.ne'
    nlinarith [mul_pos h4 h6, sq_nonneg (|q z|⁻¹)]
  · -- normalize
    set c : ℝ := (Real.sqrt (N z))⁻¹ with hc
    have hs : 0 < Real.sqrt (N z) := Real.sqrt_pos.mpr h0
    have hc2 : c ^ 2 * N z = 1 := by
      rw [hc, inv_pow, Real.sq_sqrt h0.le, inv_mul_cancel₀ h0.ne']
    have h1 := h (c • z)
    rw [hq, hN, hc2, mul_one] at h1
    have h2 : ε * Real.exp κ ≤ 2 * ε := by
      have : Real.exp κ ≤ 2 := (Real.exp_le_exp.mpr hκ).trans he
      nlinarith
    have h3 := see_abs_of_exp (h1.trans h2) (by linarith)
    rw [abs_mul, abs_of_nonneg (sq_nonneg c)] at h3
    calc |q z| = (c ^ 2 * N z) * |q z| := by rw [hc2, one_mul]
      _ = N z * (c ^ 2 * |q z|) := by ring
      _ ≤ N z * (2 * (2 * ε)) := mul_le_mul_of_nonneg_left h3 h0.le
      _ = _ := by ring

section Form

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (Pt : Finset (Seed m 𝒟.L))
  (J : Finset (TorusSite (m * 𝒟.L)))

/-- The symmetric bilinear form of a quadratic letter. -/
noncomputable def GasData.seePolar (z w : GasData.Field M m 𝒟.L) : ℝ :=
  1 / 4 * ∑ x, ∑ y, moeb (fun I => 𝒟.ratioMat m Pt I x y) J * ∑ a, (z (x, a) * w (y, a) + w (x, a) * z (y, a))

lemma see_polar_self (z : GasData.Field M m 𝒟.L) : 𝒟.seePolar m Pt J z z = 𝒟.quadAt m Pt z J := by
  unfold GasData.seePolar GasData.quadAt
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_add_distrib]; ring

lemma see_polar_add (z z' w : GasData.Field M m 𝒟.L) :
    𝒟.seePolar m Pt J (z + z') w = 𝒟.seePolar m Pt J z w + 𝒟.seePolar m Pt J z' w := by
  unfold GasData.seePolar
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by simp only [PiLp.add_apply]; ring

lemma see_polar_smul (c : ℝ) (z w : GasData.Field M m 𝒟.L) :
    𝒟.seePolar m Pt J (c • z) w = c * 𝒟.seePolar m Pt J z w := by
  unfold GasData.seePolar
  rw [mul_left_comm c]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_left_comm c]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by simp only [PiLp.smul_apply, smul_eq_mul]; ring

lemma see_polar_comm (z w : GasData.Field M m 𝒟.L) : 𝒟.seePolar m Pt J z w = 𝒟.seePolar m Pt J w z := by
  unfold GasData.seePolar
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The polar form as a linear map in both arguments. -/
noncomputable def GasData.seePolarL : GasData.Field M m 𝒟.L →ₗ[ℝ] GasData.Field M m 𝒟.L →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (𝒟.seePolar m Pt J) (see_polar_add 𝒟 m Pt J) (fun c z w => see_polar_smul 𝒟 m Pt J c z w)
    (fun z w w' => by rw [see_polar_comm, see_polar_add, see_polar_comm 𝒟 m Pt J w, see_polar_comm 𝒟 m Pt J w'])
    fun c z w => by rw [see_polar_comm, see_polar_smul, see_polar_comm 𝒟 m Pt J w]; rfl

variable {𝒟 m Pt J}

lemma see_quad_expand (c : ℝ) (z w : GasData.Field M m 𝒟.L) : 𝒟.quadAt m Pt (z + c • w) J =
    𝒟.quadAt m Pt z J + 2 * c * 𝒟.seePolar m Pt J z w + c ^ 2 * 𝒟.quadAt m Pt w J := by
  rw [← see_polar_self, ← see_polar_self, ← see_polar_self, see_polar_add, see_polar_smul,
    see_polar_comm 𝒟 m Pt J z (z + c • w), see_polar_comm 𝒟 m Pt J w (z + c • w), see_polar_add, see_polar_add,
    see_polar_smul, see_polar_smul, see_polar_comm 𝒟 m Pt J w z]
  ring

lemma see_quad_scale (c : ℝ) (z : GasData.Field M m 𝒟.L) : 𝒟.quadAt m Pt (c • z) J = c ^ 2 * 𝒟.quadAt m Pt z J := by
  rw [← see_polar_self, ← see_polar_self, see_polar_smul, see_polar_comm, see_polar_smul]; ring

lemma see_fieldSq_scale (α : Atom m 𝒟.L) (c : ℝ) (z : GasData.Field M m 𝒟.L) :
    𝒟.fieldSq m α (c • z) = c ^ 2 * 𝒟.fieldSq m α z := by
  unfold GasData.fieldSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by simp only [PiLp.smul_apply, smul_eq_mul]; ring

lemma see_fieldSq_nonneg (α : Atom m 𝒟.L) (z : GasData.Field M m 𝒟.L) : 0 ≤ 𝒟.fieldSq m α z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma see_fieldSq_le_norm (α : Atom m 𝒟.L) (z : GasData.Field M m 𝒟.L) : 𝒟.fieldSq m α z ≤ ‖z‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The quadratic form does not see a field that vanishes on the support. -/
lemma see_quad_local {α : Atom m 𝒟.L} {C : ℝ} (hq : ∀ z, |𝒟.quadAt m Pt z J| ≤ C * 𝒟.fieldSq m α z)
    {z z' : GasData.Field M m 𝒟.L} (h : ∀ x, blockOfFine m 𝒟.L x ∈ 𝒟.supp m α → ∀ a, z (x, a) = z' (x, a)) :
    𝒟.quadAt m Pt z J = 𝒟.quadAt m Pt z' J := by
  set w := z' - z with hw
  have hw0 : ∀ x, blockOfFine m 𝒟.L x ∈ 𝒟.supp m α → ∀ a, w (x, a) = 0 := fun x hx a => by
    simp only [hw, PiLp.sub_apply, h x hx a, sub_self]
  have h1 : 𝒟.fieldSq m α w = 0 := Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun a _ => by
    rw [hw0 x (Finset.mem_filter.mp hx).2 a]; ring
  have h2 : 𝒟.quadAt m Pt w J = 0 := by
    have := hq w
    rw [h1, mul_zero] at this
    exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
  have h3 : ∀ c : ℝ, |𝒟.quadAt m Pt z J + 2 * c * 𝒟.seePolar m Pt J z w| ≤ C * 𝒟.fieldSq m α z := by
    intro c
    have h4 := hq (z + c • w)
    have h5 : 𝒟.fieldSq m α (z + c • w) = 𝒟.fieldSq m α z := by
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun a _ => ?_
      simp only [PiLp.add_apply, PiLp.smul_apply, hw0 x (Finset.mem_filter.mp hx).2 a, smul_zero, add_zero]
    rwa [h5, see_quad_expand, h2, mul_zero, add_zero] at h4
  have h6 : 𝒟.seePolar m Pt J z w = 0 := by
    by_contra hne
    set P := 𝒟.seePolar m Pt J z w
    set Q := 𝒟.quadAt m Pt z J
    set S := C * 𝒟.fieldSq m α z
    have h7 := h3 ((|Q| + |S| + 1) / P)
    have h8 : 2 * ((|Q| + |S| + 1) / P) * P = 2 * (|Q| + |S| + 1) := by field_simp
    rw [h8] at h7
    have h9 := (abs_le.mp h7).2
    linarith [neg_abs_le Q, le_abs_self S, abs_nonneg Q, abs_nonneg S]
  have h10 := see_quad_expand (Pt := Pt) (J := J) 1 z w
  rw [h6, h2, one_smul] at h10
  have h11 : z + w = z' := by rw [hw]; abel
  rw [h11] at h10
  rw [h10]; ring

/-- The polar form is bounded by the quadratic form. -/
lemma see_polar_bound {α : Atom m 𝒟.L} {C : ℝ} (hC : 0 ≤ C) (hq : ∀ z, |𝒟.quadAt m Pt z J| ≤ C * 𝒟.fieldSq m α z)
    (z w : GasData.Field M m 𝒟.L) : |𝒟.seePolar m Pt J z w| ≤ C * (‖z‖ * ‖w‖) := by
  have hunit : ∀ z w : GasData.Field M m 𝒟.L, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → |𝒟.seePolar m Pt J z w| ≤ C := by
    intro z w hz hw
    have h1 := see_quad_expand (Pt := Pt) (J := J) 1 z w
    have h2 := see_quad_expand (Pt := Pt) (J := J) (-1) z w
    have h3 : 𝒟.seePolar m Pt J z w = 1 / 4 * (𝒟.quadAt m Pt (z + (1 : ℝ) • w) J -
        𝒟.quadAt m Pt (z + (-1 : ℝ) • w) J) := by rw [h1, h2]; ring
    have h4 : ∀ c : ℝ, |𝒟.quadAt m Pt (z + c • w) J| ≤ C * ‖z + c • w‖ ^ 2 := fun c =>
      (hq _).trans (mul_le_mul_of_nonneg_left (see_fieldSq_le_norm α _) hC)
    have h5 := parallelogram_law_with_norm ℝ z w
    have h6 : ‖z + (1 : ℝ) • w‖ ^ 2 + ‖z + (-1 : ℝ) • w‖ ^ 2 ≤ 4 := by
      rw [one_smul, neg_one_smul, ← sub_eq_add_neg]
      nlinarith [norm_nonneg z, norm_nonneg w]
    rw [h3, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have h7 := abs_sub (𝒟.quadAt m Pt (z + (1 : ℝ) • w) J) (𝒟.quadAt m Pt (z + (-1 : ℝ) • w) J)
    have h8 := mul_le_mul_of_nonneg_left h6 hC
    nlinarith [h4 1, h4 (-1)]
  by_cases hz : z = 0
  · have : 𝒟.seePolar m Pt J z w = 0 := by
      have := see_polar_smul 𝒟 m Pt J 0 z w; rw [zero_smul, zero_mul] at this; rw [hz]; exact this
    rw [this, abs_zero]; positivity
  by_cases hw : w = 0
  · have : 𝒟.seePolar m Pt J z w = 0 := by
      have := see_polar_smul 𝒟 m Pt J 0 w z
      rw [zero_smul, zero_mul] at this; rw [hw, see_polar_comm]; exact this
    rw [this, abs_zero]; positivity
  have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have h1 := hunit (‖z‖⁻¹ • z) (‖w‖⁻¹ • w) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz'.ne'])
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw'.ne'])
  rw [see_polar_smul, see_polar_comm, see_polar_smul, see_polar_comm, abs_mul, abs_mul, abs_inv, abs_inv, abs_norm,
    abs_norm] at h1
  calc |𝒟.seePolar m Pt J z w| = ‖z‖ * ‖w‖ * (‖z‖⁻¹ * (‖w‖⁻¹ * |𝒟.seePolar m Pt J z w|)) := by field_simp
    _ ≤ ‖z‖ * ‖w‖ * C := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

end Form

/-- The rate of a quadratic letter. -/
lemma see_quad_arith {E B s n f z : ℝ} (hE : 10 ^ 18 ≤ E) (hB : 1 ≤ B) (hs : 1 ≤ s) (hn0 : 0 ≤ n) (hn : n ≤ E * s)
    (hf : 1 ≤ f) (hz : z ^ 2 ≤ f - 1) :
    40320 * (1 + 4 * ((z + n * (2 * E)) * (z + n * (2 * E)))) * (E * B + E * B) ≤ (E * B * s) ^ 9 * f := by
  have hE1 : 1 ≤ E := by linarith
  have h1 : (z + n * (2 * E)) * (z + n * (2 * E)) ≤ 2 * (f - 1) + 8 * (E ^ 4 * s ^ 2) := by
    have h2 : (z + n * (2 * E)) * (z + n * (2 * E)) ≤ 2 * z ^ 2 + 2 * (n * (2 * E)) ^ 2 := by
      nlinarith [sq_nonneg (z - n * (2 * E))]
    have h3 : (n * (2 * E)) ^ 2 ≤ (E * s * (2 * E)) ^ 2 := by gcongr
    nlinarith
  have h4 : 1 ≤ E ^ 4 * s ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hE1) (one_le_pow₀ hs)
  have h5 : 1 + 4 * ((z + n * (2 * E)) * (z + n * (2 * E))) ≤ 41 * (E ^ 4 * s ^ 2 * f) := by
    have h6 : f ≤ E ^ 4 * s ^ 2 * f := le_mul_of_one_le_left (by linarith) h4
    have h7 : E ^ 4 * s ^ 2 ≤ E ^ 4 * s ^ 2 * f := le_mul_of_one_le_right (by linarith) hf
    linarith
  calc 40320 * (1 + 4 * ((z + n * (2 * E)) * (z + n * (2 * E)))) * (E * B + E * B)
      ≤ 40320 * (41 * (E ^ 4 * s ^ 2 * f)) * (E * B + E * B) := by gcongr
    _ = (40320 * 41 * 2) * (E ^ 5 * B * s ^ 2 * f) := by ring
    _ ≤ E * (E ^ 5 * B * s ^ 2 * f) := by gcongr; linarith
    _ = E ^ 6 * B ^ 1 * s ^ 2 * f := by ring
    _ ≤ E ^ 9 * B ^ 9 * s ^ 9 * f := by gcongr <;> norm_num
    _ = _ := by ring

section

variable (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
  (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
  (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ)

include hM hT hd0 hd0_lt hσ in
/-- **Quadratic letters.** -/
theorem see_quad_jet : GasRegime M hM T ch K d0 σ fun 𝒟 => 𝒟.SeeAtomJet 9 fun _ _ α => ∃ J, α = .quad J := by
  refine (((see_fld_jet M hM T hT ch K hd0 hd0_lt hσ).and (letter_envelope M hM T hT ch K hd0 hd0_lt hσ)).and
    ((see_reg hT).and (see_const (fun _ => (M.dim : ℝ)) fun _ _ _ _ _ _ _ => rfl))).mono ?_
  rintro 𝒟 ⟨⟨h1, hlet⟩, hreg, hdim⟩ m _ hm Γ hAdm hout V B r v hv u Z tag hon α hα hlive ⟨J, rfl⟩
  obtain ⟨hl, -, hp1, hR1, hR3, ht0, ht'0, hpe, -⟩ := see_nums hreg
  have hl1 : (1 : ℝ) ≤ 𝒟.ell := by linarith
  have hB1 := hv.one_le
  have hEB : 0 ≤ Real.exp 𝒟.p * B := by positivity
  set Pt := patOf Γ with hPt
  set A := 𝒟.seeRd m Γ with hA
  have hAh : ∀ x ∈ A, x ∉ 𝒟.hole m Pt := fun x hx => (Finset.mem_filter.mp hx).2.1
  have hsub : 𝒟.supp m (.quad J) ⊆ 𝒟.hull m Γ := Finset.subset_biUnion_of_mem _ hα
  have hmv0 : moveCfg M 𝒟.T v 0 V = V := moveCfg_zero v V
  -- the envelope
  have hhop : 𝒟.hopConn m J := by
    by_contra hcon
    exact hlive (by simp only [GasData.maj, hcon, ite_false])
  have hJ1 : 1 ≤ J.card := Finset.card_pos.mpr hhop.1
  have hmaj : 𝒟.maj m (.quad J) = 𝒟.tiny J.card := by simp only [GasData.maj, hhop, ite_true]
  have hgro : 𝒟.growth m (.quad J) = 𝒟.tiny J.card := by
    simp only [GasData.growth]; rw [max_eq_right hJ1]
  set κ := 𝒟.tiny J.card with hκ
  have hκ0 : 0 < κ := Real.exp_pos _
  have hκ1 : κ ≤ 1 / 4 := by
    have h2 : (4 : ℝ) ≤ (J.card : ℝ) * (𝒟.R : ℝ) ^ (3 / 4 : ℝ) := by
      have h3 : (4 : ℝ) ≤ (𝒟.R : ℝ) ^ (3 / 4 : ℝ) := by
        have h4 : (4 : ℝ) ^ (2 : ℝ) ≤ 𝒟.R := by
          have h5 := hreg.R_lo
          have h6 : ((10 : ℝ) ^ 6) ^ 2 ≤ 𝒟.ell ^ 2 := pow_le_pow_left₀ (by norm_num) hl 2
          have h7 : (4 : ℝ) ^ (2 : ℝ) = 16 := by norm_num
          rw [h7]
          linarith [show (16 : ℝ) ≤ ((10 : ℝ) ^ 6) ^ 2 by norm_num]
        calc (4 : ℝ) ≤ 4 ^ (3 / 2 : ℝ) := by
              nth_rewrite 1 [← Real.rpow_one 4]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = ((4 : ℝ) ^ (2 : ℝ)) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ _ := Real.rpow_le_rpow (by positivity) h4 (by norm_num)
      have h5 : (1 : ℝ) ≤ J.card := by exact_mod_cast hJ1
      nlinarith
    calc κ ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / 4 := by
          rw [Real.exp_neg, ← one_div]
          exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (4 : ℝ)])
  set ε := κ / 2 with hε
  have hval : ∀ z : GasData.Field M m 𝒟.L, |Real.exp (𝒟.quadAt m Pt z J) - 1| ≤
      ε * Real.exp (κ * 𝒟.fieldSq m (.quad J) z) := by
    intro z
    have h6 := (hlet m hm (.quad J) not_false (fun s hs => by cases hs)).1 (4 * 𝒟.t') (Or.inr rfl) Pt trivial V
      (fun e he1 he2 _ => (hv.small e (hsub he1) (hsub he2)).le) u tag z
    rwa [hmaj, hgro] at h6
  have hsmall : ∀ z : GasData.Field M m 𝒟.L, |𝒟.quadAt m Pt z J| ≤ 4 * ε * 𝒟.fieldSq m (.quad J) z :=
    see_quad_small (fun c z => see_quad_scale c z) (fun c z => see_fieldSq_scale _ c z)
      (fun z => see_fieldSq_nonneg _ z) (by positivity) (by linarith) (by linarith) hval
  -- the field on the support
  let S : Finset (TorusSite (m * 𝒟.L)) := A.filter fun x => blockOfFine m 𝒟.L x ∈ 𝒟.supp m (.quad J)
  let Z₀ : GasData.Field M m 𝒟.L := WithLp.toLp 2 fun xa =>
    if blockOfFine m 𝒟.L xa.1 ∈ 𝒟.supp m (.quad J) then 𝒟.seeFld m Pt A V u Z xa else 0
  let ζ : (Fin r → ℝ) → GasData.Field M m 𝒟.L := fun θ => Z₀ + WithLp.toLp 2 fun xa =>
    if xa ∈ S ×ˢ (Finset.univ : Finset (Fin M.dim)) then
      𝒟.seeFld m Pt A (moveCfg M 𝒟.T v θ V) u Z xa - 𝒟.seeFld m Pt A (moveCfg M 𝒟.T v 0 V) u Z xa else 0
  have hloc : ∀ θ, 𝒟.quadAt m Pt (𝒟.seeFld m Pt A (moveCfg M 𝒟.T v θ V) u Z) J = 𝒟.quadAt m Pt (ζ θ) J := by
    intro θ
    refine see_quad_local hsmall fun x hx a => ?_
    have h7 : ζ θ (x, a) = (if blockOfFine m 𝒟.L x ∈ 𝒟.supp m (.quad J) then 𝒟.seeFld m Pt A V u Z (x, a) else 0) +
        if (x, a) ∈ S ×ˢ (Finset.univ : Finset (Fin M.dim)) then
          𝒟.seeFld m Pt A (moveCfg M 𝒟.T v θ V) u Z (x, a) - 𝒟.seeFld m Pt A (moveCfg M 𝒟.T v 0 V) u Z (x, a)
        else 0 := rfl
    rw [h7, ite_eq_left hx]
    by_cases hxA : x ∈ A
    · rw [ite_eq_left (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hxA, hx⟩, Finset.mem_univ a⟩), hmv0]; ring
    · rw [ite_eq_right fun h8 => hxA (Finset.mem_filter.mp (Finset.mem_product.mp h8).1).1, add_zero]
      show (if x ∈ 𝒟.hole m Pt then (0 : ℝ) else if x ∈ A then _ else Z (x, a)) =
        if x ∈ 𝒟.hole m Pt then (0 : ℝ) else if x ∈ A then _ else Z (x, a)
      simp only [hxA, ite_false]
  set n : ℝ := ((S ×ˢ (Finset.univ : Finset (Fin M.dim))).card : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have jζ : SeeJet ζ (‖Z₀‖ + n * (2 * Real.exp 𝒟.p)) (Real.exp 𝒟.p * B) := by
    refine (SeeJet.const Z₀ hEB le_rfl).add ?_
    refine (see_jet_field (S := S ×ˢ (Finset.univ : Finset (Fin M.dim))) (f := fun xa θ =>
      𝒟.seeFld m Pt A (moveCfg M 𝒟.T v θ V) u Z xa - 𝒟.seeFld m Pt A (moveCfg M 𝒟.T v 0 V) u Z xa)
      (a := 2 * Real.exp 𝒟.p) (D := Real.exp 𝒟.p * B) (by positivity) hEB fun xa hxa => ?_).congr
      (Filter.Eventually.of_forall fun θ => ?_)
    swap
    · ext xa
      by_cases hxa : xa ∈ S ×ˢ (Finset.univ : Finset (Fin M.dim))
      · exact (ite_eq_left hxa).trans (ite_eq_left hxa).symm
      · exact (ite_eq_right hxa).trans (ite_eq_right hxa).symm
    have hx := (Finset.mem_filter.mp (Finset.mem_product.mp hxa).1).1
    exact (h1 m hm (𝒟.hull m Γ) V B r v hv Pt A u Z xa.1 hx (hAh _ hx) (GasData.see_rd_interior 𝒟 m hreg hm hx)
      (fun y hy => by rw [Finset.mem_singleton.mp hy]; exact hon xa.1 hx) xa.2).sub_start hEB
  have ha0 : 0 ≤ ‖Z₀‖ + n * (2 * Real.exp 𝒟.p) := by positivity
  -- the bilinear form divided by its small factor
  have hε0 : 0 < ε := by positivity
  let L₂ : GasData.Field M m 𝒟.L →L[ℝ] GasData.Field M m 𝒟.L →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂ (ε⁻¹ • 𝒟.seePolarL m Pt J) 4 fun z w => by
      have h9 := see_polar_bound (by positivity) hsmall z w
      show ‖ε⁻¹ * 𝒟.seePolar m Pt J z w‖ ≤ _
      rw [norm_mul, Real.norm_of_nonneg (inv_pos.mpr hε0).le, Real.norm_eq_abs]
      calc ε⁻¹ * |𝒟.seePolar m Pt J z w| ≤ ε⁻¹ * (4 * ε * (‖z‖ * ‖w‖)) := by gcongr
        _ = 4 * ‖z‖ * ‖w‖ := by field_simp
  have hL₂ : ‖L₂‖ ≤ 4 := LinearMap.mkContinuous₂_norm_le _ (by norm_num) _
  have jg := jζ.bilin L₂ jζ ha0 hEB hL₂
  have hg : ∀ θ, ε * L₂ (ζ θ) (ζ θ) = 𝒟.quadAt m Pt (𝒟.seeFld m Pt A (moveCfg M 𝒟.T v θ V) u Z) J := by
    intro θ
    have h10 : L₂ (ζ θ) (ζ θ) = ε⁻¹ * 𝒟.seePolar m Pt J (ζ θ) (ζ θ) := rfl
    rw [h10, mul_inv_cancel_left₀ hε0.ne', see_polar_self, hloc]
  -- the exponential
  set f₀ := 𝒟.fieldSq m (.quad J) (𝒟.seeFld m Pt A V u Z) with hf₀
  have hf₀0 : 0 ≤ f₀ := see_fieldSq_nonneg _ _
  have h11 : |Real.exp (ε * L₂ (ζ 0) (ζ 0)) - 1| ≤ ε * Real.exp (2 * (κ * f₀)) := by
    rw [hg, hmv0]
    refine (hval _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hε0.le)
    nlinarith [mul_nonneg hκ0.le hf₀0]
  have h12 : ε * Real.exp (ε * L₂ (ζ 0) (ζ 0)) ≤ ε * Real.exp (2 * (κ * f₀)) := by
    rw [hg, hmv0]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((le_abs_self _).trans ((hsmall _).trans (le_of_eq ?_)))) hε0.le
    rw [hε, hf₀]; ring
  have jexp := SeeJet.exp_sub_one jg (by positivity) (by positivity) hε0.le (by linarith) h11 h12
  have hform : (fun θ : Fin r → ℝ => 𝒟.atomVal m (4 * 𝒟.t') Pt (moveCfg M 𝒟.T v θ V) u tag
      (𝒟.seeFld m Pt A (moveCfg M 𝒟.T v θ V) u Z) (.quad J)) = fun θ => Real.exp (ε * L₂ (ζ θ) (ζ θ)) - 1 :=
    funext fun θ => by rw [hg]; rfl
  have hsz : 𝒟.seeSize m (.quad J) = ε := by
    unfold GasData.seeSize
    rw [ite_eq_right (show ¬(Atom.quad J : Atom m 𝒟.L).IsCov from not_false),
      ite_eq_right fun ⟨s, hs⟩ => (by cases hs), hmaj]
  rw [hform, hsz, hgro]
  refine jexp.mono (by positivity) le_rfl (by positivity) ?_
  -- the rate
  set s : ℝ := 1 + (𝒟.loadOf m Γ : ℝ) with hs
  have hs1 : 1 ≤ s := by have := Nat.cast_nonneg (α := ℝ) (𝒟.loadOf m Γ); linarith
  have hnle : n ≤ Real.exp 𝒟.p * s := by
    have h13 : (S.card : ℝ) ≤ (𝒟.R : ℝ) ^ 6 * s :=
      le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (GasData.see_rd_card 𝒟 m hreg hm Γ)
    have h14 : n = S.card * M.dim := by
      rw [hn, Finset.card_product, Finset.card_univ, Fintype.card_fin]; push_cast; ring
    have h15 : (𝒟.R : ℝ) ^ 6 * 𝒟.ell ≤ Real.exp 𝒟.p := by
      calc (𝒟.R : ℝ) ^ 6 * 𝒟.ell ≤ (𝒟.ell ^ 3) ^ 6 * 𝒟.ell := by gcongr
        _ = 𝒟.ell * 𝒟.ell ^ 18 := by ring
        _ ≤ 𝒟.p := see_ell_pow hreg (by norm_num)
        _ ≤ _ := by linarith
    rw [h14]
    calc (S.card : ℝ) * M.dim ≤ (𝒟.R : ℝ) ^ 6 * s * 𝒟.ell := by gcongr
      _ = (𝒟.R : ℝ) ^ 6 * 𝒟.ell * s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h15 (by linarith)
  have hZ₀ : ‖Z₀‖ ^ 2 ≤ (1 + 𝒟.seeFldOn m (𝒟.hull m Γ) (𝒟.seeFld m Pt A V u Z)) - 1 := by
    rw [add_sub_cancel_left, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    unfold GasData.seeFldOn
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun x => blockOfFine m 𝒟.L x ∈ 𝒟.hull m Γ))]
    · refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun a _ => ?_
      show (if blockOfFine m 𝒟.L x ∈ 𝒟.supp m (.quad J) then 𝒟.seeFld m Pt A V u Z (x, a) else 0) ^ 2 ≤ _
      split_ifs
      · exact le_rfl
      · rw [zero_pow two_ne_zero]; exact sq_nonneg _
    · intro x _ hx
      refine Finset.sum_eq_zero fun a _ => ?_
      show (if blockOfFine m 𝒟.L x ∈ 𝒟.supp m (.quad J) then 𝒟.seeFld m Pt A V u Z (x, a) else 0) ^ 2 = 0
      rw [ite_eq_right fun h16 => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub h16⟩)]; ring
  have hE18 : (10 : ℝ) ^ 18 ≤ Real.exp 𝒟.p := by
    have h20 := see_ell_pow hreg (n := 2) (by norm_num)
    have h21 : (10 : ℝ) ^ 18 ≤ 𝒟.ell * 𝒟.ell ^ 2 := by
      calc (10 : ℝ) ^ 18 = 10 ^ 6 * (10 ^ 6) ^ 2 := by norm_num
        _ ≤ _ := by gcongr
    linarith
  have hf := see_fldOn_nonneg 𝒟 m (𝒟.hull m Γ) (𝒟.seeFld m Pt A V u Z)
  exact see_quad_arith hE18 hB1 hs1 hn0 hnle (by linarith) hZ₀

end

end PCMMassGap
