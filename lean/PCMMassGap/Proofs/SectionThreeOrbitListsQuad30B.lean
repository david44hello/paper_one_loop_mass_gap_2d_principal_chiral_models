-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitListsList30B
import Mathlib

/-!
# Section 3, the canonical orbit: the quadratic part of a polynomial functional

Norm of `lst_quad`, `lst_aff`, `lst_pack`, color isotropy, affine trace of the packets.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-! ### 1. Weights -/

/-- The packet weight as a function of the letters. -/
noncomputable def lst_qw (σ : ℝ) {d : ℕ} (x : Fin 2 → CLeg d) : ℝ := quadPacketWeight σ ((x 0).1, (x 1).1)

lemma lst_qpw_eq (σ : ℝ) (rs : LatticeSite × LatticeSite) : quadPacketWeight σ rs =
    pathWeight σ (1 + (latDist 0 rs.1 + latDist 0 rs.2)) + |lst_dot rs| * pathWeight σ 3 := by
  have h1 : (1 : ℝ) + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ) = 1 + (latDist 0 rs.1 + latDist 0 rs.2) := by
    rw [lst_latDist_zero, lst_latDist_zero]; push_cast; ring
  unfold quadPacketWeight lst_dot
  rw [h1]

lemma lst_abs_dot_le (rs : LatticeSite × LatticeSite) : |lst_dot rs| ≤ (2 + (latDist 0 rs.1 + latDist 0 rs.2)) ^ 2 := by
  rw [lst_latDist_zero, lst_latDist_zero]
  unfold lst_dot
  push_cast
  have h1 := abs_nonneg (rs.1.1 : ℝ)
  have h2 := abs_nonneg (rs.1.2 : ℝ)
  have h3 := abs_nonneg (rs.2.1 : ℝ)
  have h4 := abs_nonneg (rs.2.2 : ℝ)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  nlinarith [mul_nonneg h1 h2, mul_nonneg h1 h3, mul_nonneg h1 h4, mul_nonneg h2 h3, mul_nonneg h2 h4, mul_nonneg h3 h4,
    sq_nonneg (|(rs.1.1 : ℝ)|), sq_nonneg (|(rs.1.2 : ℝ)|), sq_nonneg (|(rs.2.1 : ℝ)|), sq_nonneg (|(rs.2.2 : ℝ)|)]

/-- Constant of the change of weights. -/
noncomputable def lst_Cq (σ ρ : ℝ) : ℝ := lst_C σ ρ + (2 + 2 / ρ) ^ 2 * pathWeight σ 3

lemma one_le_lst_Cq {σ ρ : ℝ} (hσ : 0 ≤ σ) (hσρ : σ < ρ) : 1 ≤ lst_Cq σ ρ := by
  unfold lst_Cq
  have h1 := one_le_lst_C hσ hσρ
  have h2 : 0 ≤ (2 + 2 / ρ) ^ 2 * pathWeight σ 3 := mul_nonneg (sq_nonneg _) (pathWeight_pos (by norm_num)).le
  linarith

lemma lst_qpw_le {σ ρ : ℝ} (hσ : 0 ≤ σ) (hσρ : σ < ρ) (rs : LatticeSite × LatticeSite) :
    quadPacketWeight σ rs ≤ lst_Cq σ ρ * Real.exp (ρ * (latDist 0 rs.1 + latDist 0 rs.2)) := by
  have hs : (0 : ℝ) ≤ latDist 0 rs.1 + latDist 0 rs.2 := add_nonneg (latDist_nonneg_oc _ _) (latDist_nonneg_oc _ _)
  have hρ : 0 < ρ := hσ.trans_lt hσρ
  rw [lst_qpw_eq]
  unfold lst_Cq lst_C
  rw [add_mul]
  refine add_le_add (lst_pathWeight_le hσρ hs) ?_
  calc _ ≤ ((2 + 2 / ρ) ^ 2 * Real.exp (ρ * (latDist 0 rs.1 + latDist 0 rs.2))) * pathWeight σ 3 :=
        mul_le_mul_of_nonneg_right ((lst_abs_dot_le rs).trans (lst_sq_le hρ hs)) (pathWeight_pos (by norm_num)).le
    _ = _ := by ring

lemma lst_qw_pos (σ : ℝ) {d : ℕ} (x : Fin 2 → CLeg d) : 0 < lst_qw σ x := quadPacketWeight_pos σ _

lemma lst_dot_le_qpw {σ : ℝ} (hσ : 0 ≤ σ) (rs : LatticeSite × LatticeSite) : |lst_dot rs| ≤ quadPacketWeight σ rs := by
  rw [lst_qpw_eq]
  have h1 : 0 ≤ pathWeight σ (1 + (latDist 0 rs.1 + latDist 0 rs.2)) :=
    (pathWeight_pos (by linarith [latDist_nonneg_oc 0 rs.1, latDist_nonneg_oc 0 rs.2])).le
  have h2 := le_mul_of_one_le_right (abs_nonneg (lst_dot rs)) (one_le_pathWeight hσ (by norm_num : (0 : ℝ) ≤ 3))
  linarith

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {σ ρ A B β : ℝ}
  {D : Finset ℕ} {P P' : (CLeg M.dim → ℝ) → ℝ}

/-! ### 2. Norms -/

/-- Weighted sums of the quadratic coefficients. -/
def LstBq (σ A β : ℝ) (P P' : (CLeg M.dim → ℝ) → ℝ) : Prop :=
  ∀ S : Finset (Fin 2 → CLeg M.dim), ∑ x ∈ S, pairNorm A (lst_coef P x, lst_coef P' x) * lst_qw σ x ≤ β

/-- Weighted sums of the coefficients per color. -/
def LstBr (σ A β : ℝ) (P P' : (CLeg M.dim → ℝ) → ℝ) : Prop :=
  ∀ S : Finset (LatticeSite × LatticeSite), ∑ rs ∈ S, pairNorm A (lst_raw M P rs, lst_raw M P' rs) *
    quadPacketWeight σ rs ≤ β

lemma lst_dim_pos (M : PCMGroupRep) : (0 : ℝ) < M.dim := by exact_mod_cast M.dim_pos

lemma LstBq.raw (hA : 0 ≤ A) (h : LstBq σ A β P P') : LstBr σ A ((M.dim : ℝ)⁻¹ * β) P P' := fun S => by
  classical
  have hd : (0 : ℝ) ≤ (M.dim : ℝ)⁻¹ := inv_nonneg.mpr (lst_dim_pos M).le
  let e : (LatticeSite × LatticeSite) × Fin M.dim ↪ (Fin 2 → CLeg M.dim) :=
    ⟨fun p => ![(p.1.1, p.2), (p.1.2, p.2)], fun p p' hp => by
      have h0 := congrFun hp 0
      have h1 := congrFun hp 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.injEq] at h0 h1
      exact Prod.ext (Prod.ext h0.1 h1.1) h0.2⟩
  have h1 := h ((S ×ˢ Finset.univ).map e)
  rw [Finset.sum_map, Finset.sum_product] at h1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hd)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun rs _ => ?_
  have h2 : ((lst_raw M P rs, lst_raw M P' rs) : RPair) = (M.dim : ℝ)⁻¹ • ∑ a : Fin M.dim,
      ((lst_coef P ![(rs.1, a), (rs.2, a)], lst_coef P' ![(rs.1, a), (rs.2, a)]) : RPair) := by
    ext
    · simp [lst_raw, Prod.fst_sum]
    · simp [lst_raw, Prod.snd_sum]
  rw [h2, pairNorm_smul, abs_of_nonneg hd, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hd
  have h3 := mul_le_mul_of_nonneg_right (pairNorm_sum_le hA Finset.univ fun a : Fin M.dim =>
    ((lst_coef P ![(rs.1, a), (rs.2, a)], lst_coef P' ![(rs.1, a), (rs.2, a)]) : RPair)) (quadPacketWeight_pos σ rs).le
  rw [Finset.sum_mul] at h3
  exact h3

lemma LstBr.summable (hA : 0 ≤ A) (h : LstBr σ A β P P') :
    (Summable fun rs => |lst_raw M P rs| * quadPacketWeight σ rs) ∧
      Summable fun rs => |lst_raw M P' rs| * quadPacketWeight σ rs := by
  have hw : ∀ rs : LatticeSite × LatticeSite, 0 ≤ quadPacketWeight σ rs := fun rs => (quadPacketWeight_pos σ rs).le
  constructor
  · refine summable_of_sum_le (fun p => mul_nonneg (abs_nonneg _) (hw p)) fun S =>
      le_trans (Finset.sum_le_sum fun p _ => ?_) (h S)
    exact mul_le_mul_of_nonneg_right ((norm_fst_le (lst_raw M P p, lst_raw M P' p)).trans (norm_le_pairNorm hA _)) (hw p)
  · refine summable_of_sum_le (fun p => mul_nonneg (abs_nonneg _) (hw p)) fun S =>
      le_trans (Finset.sum_le_sum fun p _ => ?_) (h S)
    exact mul_le_mul_of_nonneg_right ((norm_snd_le (lst_raw M P p, lst_raw M P' p)).trans (norm_le_pairNorm hA _)) (hw p)

lemma lst_quad_coeff_of (h : Summable fun rs => |lst_raw M P rs| * quadPacketWeight σ rs) :
    (lst_quad M σ P).coeff = lst_raw M P := by
  unfold lst_quad
  rw [dite_eq_left h]

lemma lst_bq_of_rep (hσ : 0 ≤ σ) (hσρ : σ < ρ) (hD : ∀ n ∈ D, n ≤ 6) (hA : 0 ≤ A) (h : LstRep D A ρ B P P') :
    LstBq σ A (lst_Cq σ ρ * B) P P' := by
  obtain ⟨F, hF, hdeg, hval⟩ := h
  have hC : 0 ≤ lst_Cq σ ρ := by linarith [one_le_lst_Cq hσ hσρ]
  refine lst_coef_norm hA (hσ.trans hσρ.le) hD hF hdeg hval (W' := fun i => lst_Cq σ ρ * mprod (cwt ρ) (F.m i))
    (lst_qw_pos σ) (fun i => mul_nonneg hC (mprod_nonneg (fun y => (cwt_pos ρ y).le) _)) (fun p => ?_) fun S => ?_
  · refine (lst_qpw_le hσ hσρ _).trans (le_of_eq ?_)
    rw [← lst_prod_th F (cwt ρ) p, Fin.prod_univ_two]
    unfold cwt
    rw [← Real.exp_add, ← mul_add]
  · calc _ = lst_Cq σ ρ * ∑ i ∈ S, pairNorm A (F.a i) * mprod (cwt ρ) (F.m i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hF S) hC

lemma lst_rep_nonneg (h : LstRep D A ρ B P P') : 0 ≤ B := by
  obtain ⟨F, hF, -⟩ := h
  exact hF.nonneg

lemma lst_br_of_rep (hσ : 0 ≤ σ) (hσρ : σ < ρ) (hD : ∀ n ∈ D, n ≤ 6) (hA : 0 ≤ A) (h : LstRep D A ρ B P P') :
    LstBr σ A (lst_Cq σ ρ * B) P P' := fun S => by
  refine ((lst_bq_of_rep hσ hσρ hD hA h).raw hA S).trans ?_
  have h1 : (1 : ℝ) ≤ M.dim := by exact_mod_cast M.dim_pos
  have h2 : 0 ≤ lst_Cq σ ρ * B := mul_nonneg (by linarith [one_le_lst_Cq hσ hσρ]) (lst_rep_nonneg h)
  exact mul_le_of_le_one_left h2 (inv_le_one_of_one_le₀ h1)

lemma lst_dot_summable (hσ : 0 ≤ σ) {f : LatticeSite × LatticeSite → ℝ}
    (h : Summable fun rs => |f rs| * quadPacketWeight σ rs) : Summable fun rs => f rs * lst_dot rs := by
  refine Summable.of_norm_bounded h fun rs => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (lst_dot_le_qpw hσ rs) (abs_nonneg _)

/-- The affine trace in the pair norm. -/
lemma LstBr.aff (hσ : 0 ≤ σ) (hA : 0 ≤ A) (h : LstBr σ A β P P') : pairNorm A (lst_aff M P, lst_aff M P') ≤ β := by
  have h1 := (lst_dot_summable hσ (h.summable hA).1).hasSum.prodMk (lst_dot_summable hσ (h.summable hA).2).hasSum
  unfold lst_aff
  rw [← h1.tsum_eq]
  refine pairNorm_tsum_le_of_sum_le hA fun S => le_trans (Finset.sum_le_sum fun rs _ => ?_) (h S)
  have h2 : ((lst_raw M P rs * lst_dot rs, lst_raw M P' rs * lst_dot rs) : RPair) =
      lst_dot rs • ((lst_raw M P rs, lst_raw M P' rs) : RPair) := by
    ext
    · exact mul_comm _ _
    · exact mul_comm _ _
  rw [h2, pairNorm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (lst_dot_le_qpw hσ rs) (pairNorm_nonneg hA _)

lemma lst_pack_coeff {K : (CLeg M.dim → ℝ) → ℝ} (h : Summable fun rs => |lst_raw M P rs| * quadPacketWeight σ rs)
    (hK : Summable fun rs => |lst_raw M K rs| * quadPacketWeight σ rs) (rs : LatticeSite × LatticeSite) :
    (lst_pack M σ K P).coeff rs = lst_raw M P rs - lst_aff M P * lst_raw M K rs := by
  change (lst_quad M σ P).coeff rs + -(lst_aff M P * (lst_quad M σ K).coeff rs) = _
  rw [lst_quad_coeff_of h, lst_quad_coeff_of hK]; ring

/-- **Norm of the quadratic part.** -/
theorem lst_quad_norm {σ ρ : ℝ} (hσ : 0 ≤ σ) (hσρ : σ < ρ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : PCMGroupRep) (D : Finset ℕ),
    (∀ n ∈ D, n ≤ 6) → ∀ (A B : ℝ), 0 ≤ A → ∀ P P' : (CLeg M.dim → ℝ) → ℝ, LstRep D A ρ B P P' →
      (∀ S, ∑ rs ∈ S, pairNorm A ((lst_quad M σ P).coeff rs, (lst_quad M σ P').coeff rs) * quadPacketWeight σ rs ≤ C * B) ∧
      pairNorm A (lst_aff M P, lst_aff M P') ≤ C * B ∧
      ∀ (D' : Finset ℕ), (∀ n ∈ D', n ≤ 6) → ∀ (B' : ℝ) (K K' : (CLeg M.dim → ℝ) → ℝ), LstRep D' A ρ B' K K' →
        ∀ S, ∑ rs ∈ S, pairNorm A ((lst_pack M σ K P).coeff rs, (lst_pack M σ K' P').coeff rs) * quadPacketWeight σ rs ≤
          C * B * (1 + C * B') := by
  refine ⟨lst_Cq σ ρ, one_le_lst_Cq hσ hσρ, fun M D hD A B hA P P' h => ?_⟩
  have hr := lst_br_of_rep hσ hσρ hD hA h
  have hs := hr.summable hA
  have ha := hr.aff hσ hA
  refine ⟨fun S => ?_, ha, fun D' hD' B' K K' hK S => ?_⟩
  · rw [lst_quad_coeff_of hs.1, lst_quad_coeff_of hs.2]; exact hr S
  · have hk := lst_br_of_rep hσ hσρ hD' hA hK
    have hks := hk.summable hA
    have hCB : 0 ≤ lst_Cq σ ρ * B := (pairNorm_nonneg hA _).trans ha
    calc _ ≤ ∑ rs ∈ S, (pairNorm A (lst_raw M P rs, lst_raw M P' rs) * quadPacketWeight σ rs +
            lst_Cq σ ρ * B * (pairNorm A (lst_raw M K rs, lst_raw M K' rs) * quadPacketWeight σ rs)) :=
          Finset.sum_le_sum fun rs _ => by
            rw [lst_pack_coeff hs.1 hks.1, lst_pack_coeff hs.2 hks.2]
            have h1 : ((lst_raw M P rs - lst_aff M P * lst_raw M K rs, lst_raw M P' rs - lst_aff M P' * lst_raw M K' rs) : RPair) =
                (lst_raw M P rs, lst_raw M P' rs) + -((lst_aff M P, lst_aff M P') * (lst_raw M K rs, lst_raw M K' rs)) := by
              ext
              · exact sub_eq_add_neg _ _
              · exact sub_eq_add_neg _ _
            rw [h1, ← mul_assoc, ← add_mul]
            refine mul_le_mul_of_nonneg_right ((pairNorm_add_le hA _ _).trans (add_le_add_right ?_ _)) (quadPacketWeight_pos σ rs).le
            rw [pairNorm_neg]
            exact (pairNorm_mul_le hA _ _).trans (mul_le_mul_of_nonneg_right ha (pairNorm_nonneg hA _))
      _ ≤ lst_Cq σ ρ * B + lst_Cq σ ρ * B * (lst_Cq σ ρ * B') := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          exact add_le_add (hr S) (mul_le_mul_of_nonneg_left (hk S) hCB)
      _ = _ := by ring

/-- **The packets have affine trace zero.** -/
theorem lst_pack_trace {D' : Finset ℕ} {A' B' : ℝ} (hσ : 0 ≤ σ) (hσρ : σ < ρ) (hD : ∀ n ∈ D, n ≤ 6)
    (hD' : ∀ n ∈ D', n ≤ 6) (hA : 0 ≤ A) (hA' : 0 ≤ A') {K K' : (CLeg M.dim → ℝ) → ℝ}
    (h : LstRep D A ρ B P P') (hK : LstRep D' A' ρ B' K K') (h1 : lst_aff M K = 1) :
    fullQuadRawAffineCoeff (lst_pack M σ K P) = 0 := by
  have hs := ((lst_br_of_rep hσ hσρ hD hA h).summable hA).1
  have hk := ((lst_br_of_rep hσ hσρ hD' hA' hK).summable hA').1
  change ∑' rs, (lst_pack M σ K P).coeff rs * lst_dot rs = 0
  have h2 : ∀ rs, (lst_pack M σ K P).coeff rs * lst_dot rs =
      lst_raw M P rs * lst_dot rs - lst_aff M P * (lst_raw M K rs * lst_dot rs) := fun rs => by
    rw [lst_pack_coeff hs hk]; ring
  simp only [h2]
  rw [(lst_dot_summable hσ hs).tsum_sub ((lst_dot_summable hσ hk).mul_left _), tsum_mul_left]
  change lst_aff M P - lst_aff M P * lst_aff M K = 0
  rw [h1, mul_one, sub_self]

/-! ### 3. Square symmetry -/

lemma lst_raw_sq (hP : LstInv T P) (g : Fin 8) (r s : LatticeSite) :
    lst_raw M P (squareSym g r, squareSym g s) = lst_raw M P (r, s) := by
  unfold lst_raw
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← lst_coef_sq hP g ![(r, a), (s, a)], squareSym_eq_tC, squareSym_eq_tC]
  congr 1
  funext j; fin_cases j <;> rfl

lemma lst_quad_sq (hP : LstInv T P) (g : Fin 8) (r s : LatticeSite) :
    (lst_quad M σ P).coeff (squareSym g r, squareSym g s) = (lst_quad M σ P).coeff (r, s) := by
  by_cases h : Summable fun rs => |lst_raw M P rs| * quadPacketWeight σ rs
  · rw [lst_quad_coeff_of h, lst_raw_sq hP]
  · unfold lst_quad
    rw [dite_eq_right h]; rfl

/-- **The packets are invariant under the square group.** -/
theorem lst_pack_square {K : (CLeg M.dim → ℝ) → ℝ} (hP : LstInv T P) (hKi : LstInv T K) (g : Fin 8)
    (r s : LatticeSite) :
    (lst_pack M σ K P).coeff (squareSym g r, squareSym g s) = (lst_pack M σ K P).coeff (r, s) := by
  change (lst_quad M σ P).coeff _ + -(lst_aff M P * (lst_quad M σ K).coeff _) = _
  rw [lst_quad_sq hP, lst_quad_sq hKi]; rfl

/-! ### 4. Color isotropy -/

lemma lst_sum4 {κ : Type} [Fintype κ] (f : κ → κ → κ → κ → ℝ) :
    ∑ a', ∑ b', ∑ a, ∑ b, f a' b' a b = ∑ a, ∑ b, ∑ a', ∑ b', f a' b' a b := by
  calc _ = ∑ a', ∑ a, ∑ b', ∑ b, f a' b' a b := Finset.sum_congr rfl fun a' _ => Finset.sum_comm
    _ = ∑ a, ∑ a', ∑ b', ∑ b, f a' b' a b := Finset.sum_comm
    _ = ∑ a, ∑ a', ∑ b, ∑ b', f a' b' a b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- **Isotropy of the coefficients.** -/
theorem lst_coef_iso (hT : IsLieFrame M T) (hρ : 0 ≤ ρ) (hD : ∀ n ∈ D, n ≤ 6) (hA : 0 ≤ A) (h : LstRep D A ρ B P P')
    (hP : LstInv T P) (r s : LatticeSite) (a b : Fin M.dim) :
    lst_coef P ![(r, a), (s, b)] = if a = b then lst_raw M P (r, s) else 0 := by
  have hlet : ∀ c : Fin 2 → Fin M.dim, lst_let (c, ![r, s]) = ![(r, c 0), (s, c 1)] := fun c => by
    funext j; fin_cases j <;> rfl
  have hsum : ∀ f : (Fin 2 → Fin M.dim) → ℝ, ∑ c, f c = ∑ a, ∑ b, f ![a, b] := fun f => by
    rw [← (finTwoArrowEquiv (Fin M.dim)).symm.sum_comp, Fintype.sum_prod_type]; rfl
  have h1 : ∀ (u : M.G) (a b : Fin M.dim), ∑ a', ∑ b', adCoord M T u a a' * adCoord M T u b b' *
      lst_coef P ![(r, a'), (s, b')] = lst_coef P ![(r, a), (s, b)] := fun u a b => by
    have h2 := lst_coef_ad hT hρ hD hA h hP u ![r, s] ![a, b]
    rw [hsum] at h2
    simpa only [hlet, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h2
  obtain ⟨c, hc₀⟩ := lst_iso_two hT (fun a b => lst_coef P ![(r, a), (s, b)]) fun u v w => by
    have h3 : ∀ a b, lst_coef P ![(r, a), (s, b)] * (v a * w b) =
        ∑ a', ∑ b', lst_coef P ![(r, a'), (s, b')] * (adCoord M T u a' a * v a * (adCoord M T u b' b * w b)) := fun a b => by
      rw [← h1 u⁻¹ a b, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b' _ => by rw [adCoord_inv, adCoord_inv]; ring
    simp only [h3]
    unfold adAct
    simp only [Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    exact lst_sum4 fun a' b' a b => lst_coef P ![(r, a'), (s, b')] *
      (adCoord M T u a' a * v a * (adCoord M T u b' b * w b))
  have hc : ∀ a b, lst_coef P ![(r, a), (s, b)] = if a = b then c else 0 := hc₀
  rw [hc]
  split_ifs
  · unfold lst_raw
    simp only [hc, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (lst_dim_pos M).ne', one_mul]
  · rfl

/-- The part of degree two is the quadratic form of `lst_quad`. -/
theorem lst_val_two (hT : IsLieFrame M T) (hσ : 0 ≤ σ) (hσρ : σ < ρ) (hD : ∀ n ∈ D, n ≤ 6) (hA : 0 ≤ A)
    (h : LstRep D A ρ B P P') (hP : LstInv T P) {Y : CLeg M.dim → ℝ} (hY : LstFld Y) :
    lst_val (lst_color M 2 σ P) Y = lst_qval (lst_quad M σ P) Y := by
  have hρ := hσ.trans hσρ.le
  have hs := (lst_coef_polar (n := 2) hA hρ hD h (y := fun _ => Y) fun _ => hY).summable
  have hs' := (lst_letE 2 M.dim).summable_iff.mpr hs
  have h1 : lst_val (lst_color M 2 σ P) Y =
      ∑' p, ((fun x : Fin 2 → CLeg M.dim => (∏ j, Y (x j)) * lst_coef P x) ∘ lst_letE 2 M.dim) p := by
    unfold lst_val
    refine tsum_congr fun p => ?_
    rw [lst_color_coeff hσ hσρ hD hA h, mul_comm]; rfl
  rw [h1, tsum_fin_prod hs', ← (finTwoArrowEquiv LatticeSite).symm.tsum_eq]
  unfold lst_qval
  refine tsum_congr fun rs => ?_
  rw [lst_quad_coeff_of ((lst_br_of_rep hσ hσρ hD hA h).summable hA).1,
    ← (finTwoArrowEquiv (Fin M.dim)).symm.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h2 : ∀ b : Fin M.dim, ((fun x : Fin 2 → CLeg M.dim => (∏ j, Y (x j)) * lst_coef P x) ∘ lst_letE 2 M.dim)
      ((finTwoArrowEquiv (Fin M.dim)).symm (a, b), (finTwoArrowEquiv LatticeSite).symm rs) =
        if a = b then lst_raw M P rs * (Y (rs.1, a) * Y (rs.2, a)) else 0 := fun b => by
    have h3 : lst_letE 2 M.dim ((finTwoArrowEquiv (Fin M.dim)).symm (a, b), (finTwoArrowEquiv LatticeSite).symm rs) =
        ![(rs.1, a), (rs.2, b)] := by funext j; fin_cases j <;> rfl
    rw [Function.comp_apply, h3, lst_coef_iso hT hρ hD hA h hP, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    split_ifs with hab
    · rw [← hab]; ring
    · rw [mul_zero]
  simp only [h2, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **Color isotropy and the split of the quadratic part.** -/
theorem lst_quad_value {D' : Finset ℕ} {A' B' : ℝ} (hT : IsLieFrame M T) (hσ : 0 ≤ σ) (hσρ : σ < ρ)
    (hD : ∀ n ∈ D, n ≤ 6) (hD' : ∀ n ∈ D', n ≤ 6) (hA : 0 ≤ A) (hA' : 0 ≤ A') {K K' : (CLeg M.dim → ℝ) → ℝ}
    (h : LstRep D A ρ B P P') (hP : LstInv T P) (hK : LstRep D' A' ρ B' K K') (hKi : LstInv T K)
    {Y : CLeg M.dim → ℝ} (hY : LstFld Y) :
    lst_val (lst_color M 2 σ P) Y = lst_qval (lst_quad M σ P) Y ∧
      lst_val (lst_color M 2 σ P) Y = lst_aff M P * lst_val (lst_color M 2 σ K) Y + lst_qval (lst_pack M σ K P) Y := by
  have h1 := lst_val_two hT hσ hσρ hD hA h hP hY
  refine ⟨h1, ?_⟩
  rw [h1, lst_val_two hT hσ hσρ hD' hA' hK hKi hY, lst_qval_eq hσ _ hY.1, lst_qval_eq hσ _ hY.1, lst_qval_eq hσ _ hY.1,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← tsum_mul_left, ← ((lst_qval_summable hσ _ hY.1 a).mul_left _).tsum_add (lst_qval_summable hσ _ hY.1 a)]
  refine tsum_congr fun rs => ?_
  change _ = _ + ((lst_quad M σ P).coeff rs + -(lst_aff M P * (lst_quad M σ K).coeff rs)) * _
  ring

end PCMMassGap
