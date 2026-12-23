-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitListsTrace30B
import Mathlib

/-!
# Section 3, the canonical orbit: invariant lists from the coefficient polynomials

`v1.tex` lines 1190-1203. An invariant polynomial functional of the coarse field is written with the coefficient lists of
`CanonLists`. The proofs are in the parts:

* `ListsMono`, `ListsPush`, `ListsCoef`: polarization, collecting equal monomials, coefficients of a family.
* `ListsIso`: invariant tensors of degree one and two.
* `ListsColor`: `lst_color_value`, `lst_color_inv`, `lst_color_one`.
* `ListsList`: `lst_rep_color`, `lst_rep_quad`, `lst_rep_add`, `lst_rep_smul`, `lst_color_of_list`.
* `ListsQuad`: `lst_quad_norm`, `lst_quad_value`, `lst_pack_trace`, `lst_pack_square`.
* `ListsPack`: `lst_evalQuad`, `lst_quad_of_list`.
* `ListsKin`, `ListsTrace`: `lst_rep_kFam`, `lst_rep_kin`, `lst_inv_kin`, `lst_aff_kin`.

This file adds the norm of the color lists, the invariance of the coefficients of the logarithm, and rules for sums, congruence and
invariance.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-! ### 1. Norm of the color lists -/

/-- **Norm of the color lists.** The constant depends on the rates only. -/
theorem lst_color_norm {σ ρ : ℝ} (hσ : 0 ≤ σ) (hσρ : σ < ρ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : PCMGroupRep) (D : Finset ℕ),
    (∀ n ∈ D, n ≤ 6) → ∀ (A B : ℝ), 0 ≤ A → ∀ P P' : (CLeg M.dim → ℝ) → ℝ, LstRep D A ρ B P P' →
    ∀ (n : ℕ) (S : Finset ((Fin n → Fin M.dim) × (Fin n → LatticeSite))),
      ∑ p ∈ S, pairNorm A ((lst_color M n σ P).coeff p, (lst_color M n σ P').coeff p) *
        pathWeight σ (pathParam p.2) ≤ C * B :=
  ⟨lst_C σ ρ, one_le_lst_C hσ hσρ, fun _ _ hD _ _ hA _ _ h n S => (lst_bd_of_rep hσ hσρ hD hA h n).color hA S⟩

/-! ### 2. The functionals count only on fields that vanish at the origin -/

section Congr

variable {d n : ℕ}

lemma lst_coef_congr {P Q : (CLeg d → ℝ) → ℝ} (h : ∀ Y, LstFld Y → P Y = Q Y) (x : Fin n → CLeg d) :
    lst_coef P x = lst_coef Q x := by
  unfold lst_coef
  by_cases hx : ∀ j, (x j).1 ≠ 0
  · rw [ite_eq_left hx, ite_eq_left hx]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : P (lst_fld (fun j => lst_node (k j)) x) = Q (lst_fld (fun j => lst_node (k j)) x) :=
      h _ (LstFld.comb (fun j => lst_delta_fld (hx j)) fun j => lst_node (k j))
    rw [h1]
  · rw [ite_eq_right hx, ite_eq_right hx]

lemma lst_coef_add (P Q : (CLeg d → ℝ) → ℝ) (x : Fin n → CLeg d) :
    lst_coef (fun Y => P Y + Q Y) x = lst_coef P x + lst_coef Q x := by
  unfold lst_coef
  split_ifs
  · simp only [mul_add, Finset.sum_add_distrib]
  · rw [add_zero]

lemma lst_coef_smul (c : ℝ) (P : (CLeg d → ℝ) → ℝ) (x : Fin n → CLeg d) :
    lst_coef (fun Y => c * P Y) x = c * lst_coef P x := by
  unfold lst_coef
  split_ifs
  · rw [mul_left_comm, Finset.mul_sum (a := c)]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  · rw [mul_zero]

variable {P Q K K' : (CLeg M.dim → ℝ) → ℝ}

lemma lst_color_congr (h : ∀ Y, LstFld Y → P Y = Q Y) (n : ℕ) (σ : ℝ) : lst_color M n σ P = lst_color M n σ Q := by
  have h1 : ∀ p : (Fin n → Fin M.dim) × (Fin n → LatticeSite), lst_coef P (lst_let p) = lst_coef Q (lst_let p) := fun p =>
    lst_coef_congr h _
  unfold lst_color
  by_cases hs : Summable fun p : (Fin n → Fin M.dim) × (Fin n → LatticeSite) =>
      |lst_coef Q (lst_let p)| * pathWeight σ (pathParam p.2)
  · have hs' : Summable fun p : (Fin n → Fin M.dim) × (Fin n → LatticeSite) =>
        |lst_coef P (lst_let p)| * pathWeight σ (pathParam p.2) := by simpa only [h1] using hs
    rw [dite_eq_left hs', dite_eq_left hs]
    exact WeightedL1.ext (funext h1)
  · have hs' : ¬Summable fun p : (Fin n → Fin M.dim) × (Fin n → LatticeSite) =>
        |lst_coef P (lst_let p)| * pathWeight σ (pathParam p.2) := by simpa only [h1] using hs
    rw [dite_eq_right hs', dite_eq_right hs]

lemma lst_raw_congr (h : ∀ Y, LstFld Y → P Y = Q Y) : lst_raw M P = lst_raw M Q := by
  funext rs
  unfold lst_raw
  simp only [lst_coef_congr h]

lemma lst_aff_congr (h : ∀ Y, LstFld Y → P Y = Q Y) : lst_aff M P = lst_aff M Q := by
  unfold lst_aff
  rw [lst_raw_congr h]

lemma lst_quad_congr (h : ∀ Y, LstFld Y → P Y = Q Y) (σ : ℝ) : lst_quad M σ P = lst_quad M σ Q := by
  unfold lst_quad
  rw [lst_raw_congr h]

lemma lst_pack_congr (h : ∀ Y, LstFld Y → P Y = Q Y) (hK : ∀ Y, LstFld Y → K Y = K' Y) (σ : ℝ) :
    lst_pack M σ K P = lst_pack M σ K' Q := by
  unfold lst_pack
  rw [lst_quad_congr h, lst_quad_congr hK, lst_aff_congr h]

end Congr

/-! ### 3. Rules for representations -/

section Rep

variable {d : ℕ} {D D' : Finset ℕ} {A ρ ρ' B B' : ℝ} {P P' Q Q' : (CLeg d → ℝ) → ℝ}

lemma lst_rep_congr (h : LstRep D A ρ B P P') (h1 : ∀ Y, LstFld Y → Q Y = P Y) (h2 : ∀ Y, LstFld Y → Q' Y = P' Y) :
    LstRep D A ρ B Q Q' := by
  obtain ⟨F, hF, hd, hv⟩ := h
  exact ⟨F, hF, hd, fun Y hY => by rw [hv Y hY, h1 Y hY, h2 Y hY]⟩

/-- Smaller rate, larger bound, more degrees. -/
lemma lst_rep_mono (hA : 0 ≤ A) (h : LstRep D A ρ B P P') (hD : D ⊆ D') (hρ : ρ' ≤ ρ) (hB : B ≤ B') :
    LstRep D' A ρ' B' P P' := by
  obtain ⟨F, hF, hd, hv⟩ := h
  refine ⟨F, fun S => ?_, fun i hi => hD (hd i hi), hv⟩
  refine ((Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (pairNorm_nonneg hA _)).trans (hF S)).trans hB
  exact mprod_le_mprod (fun y => (cwt_pos ρ' y).le) (fun y => Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hρ (latDist_nonneg_oc _ _))) _

/-- Differences of polynomials. -/
theorem lst_rep_sub (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hD : ∀ n ∈ D, n ≤ 6) (hD' : ∀ n ∈ D', n ≤ 6)
    (h : LstRep D A ρ B P P') (h' : LstRep D' A ρ B' Q Q') :
    LstRep (D ∪ D') A ρ (B + B') (fun Y => P Y - Q Y) fun Y => P' Y - Q' Y := by
  have h1 := lst_rep_smul hA hρ hD' h' (-1) (-1) (b := 1) (by rw [pairNorm_diag]; norm_num)
  rw [one_mul] at h1
  exact lst_rep_congr (lst_rep_add hA hρ hD hD' h h1) (fun Y _ => by ring) fun Y _ => by ring

end Rep

/-- A polynomial of degree two is its own part of degree two. -/
theorem lst_val_self {σ ρ A B : ℝ} (hσ : 0 ≤ σ) (hσρ : σ < ρ) (hA : 0 ≤ A) {n : ℕ} (hn : n ≤ 6)
    {K K' : (CLeg M.dim → ℝ) → ℝ} (h : LstRep {n} A ρ B K K') {Y : CLeg M.dim → ℝ} (hY : LstFld Y) :
    lst_val (lst_color M n σ K) Y = K Y := by
  rw [lst_color_value hσ hσρ (fun k hk => by rw [Finset.mem_singleton.mp hk]; exact hn) hA h hY, Finset.sum_singleton]

/-! ### 4. Rules for invariance -/

section Inv

variable {P Q : (CLeg M.dim → ℝ) → ℝ} {σ : ℝ}

lemma LstInv.add (hP : LstInv T P) (hQ : LstInv T Q) : LstInv T fun Y => P Y + Q Y :=
  ⟨fun u Y hY => by rw [hP.ad u Y hY, hQ.ad u Y hY], fun g Y hY => by rw [hP.sq g Y hY, hQ.sq g Y hY]⟩

lemma LstInv.sub (hP : LstInv T P) (hQ : LstInv T Q) : LstInv T fun Y => P Y - Q Y :=
  ⟨fun u Y hY => by rw [hP.ad u Y hY, hQ.ad u Y hY], fun g Y hY => by rw [hP.sq g Y hY, hQ.sq g Y hY]⟩

lemma LstInv.smul (hP : LstInv T P) (c : ℝ) : LstInv T fun Y => c * P Y :=
  ⟨fun u Y hY => by rw [hP.ad u Y hY], fun g Y hY => by rw [hP.sq g Y hY]⟩

lemma LstInv.congr (hT : IsLieFrame M T) (hP : LstInv T P) (h : ∀ Y, LstFld Y → Q Y = P Y) : LstInv T Q :=
  ⟨fun u Y hY => by rw [h _ (lst_cAd_fld hT u hY), h Y hY, hP.ad u Y hY],
    fun g Y hY => by rw [h _ (lst_cSq_fld g hY), h Y hY, hP.sq g Y hY]⟩

lemma lst_val_summable (hσ : 0 ≤ σ) {n : ℕ} (c : ColorList M n σ) {Y : CLeg M.dim → ℝ} (hY : ∃ R : ℝ, ∀ y, |Y y| ≤ R) :
    Summable fun p : (Fin n → Fin M.dim) × (Fin n → LatticeSite) => c.coeff p * ∏ i, Y (p.2 i, p.1 i) := by
  obtain ⟨R, hR⟩ := hY
  refine Summable.of_norm_bounded (c.summable.mul_right (R ^ n)) fun p => ?_
  rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
  have h1 : ∏ i, |Y (p.2 i, p.1 i)| ≤ R ^ n := by
    calc _ ≤ ∏ _i : Fin n, R := by
          gcongr with i _
          exact hR _
      _ = _ := by simp
  have h2 : 1 ≤ pathWeight σ (pathParam p.2) := one_le_pathWeight hσ (by linarith [pathParam_ge_one p.2])
  exact mul_le_mul (le_mul_of_one_le_right (abs_nonneg _) h2) h1 (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    (mul_nonneg (abs_nonneg _) (by linarith))

/-- **The value of an invariant color list is invariant.** -/
theorem lst_inv_val (hT : IsLieFrame M T) (hσ : 0 ≤ σ) {n : ℕ} {c : ColorList M n σ} (hc : c.IsInvariant T) :
    LstInv T (lst_val c) := by
  constructor
  · intro u Y hY
    unfold lst_val
    rw [tsum_fin_prod (lst_val_summable hσ c (lst_cAd_fld hT u hY).1), tsum_fin_prod (lst_val_summable hσ c hY.1)]
    refine tsum_congr fun r => ?_
    have h1 : ∀ a : Fin n → Fin M.dim, ∏ i, cAd T u Y (r i, a i) =
        ∑ b : Fin n → Fin M.dim, ∏ i, adCoord M T u (a i) (b i) * Y (r i, b i) := fun a => by
      unfold cAd adAct
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    simp only [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h2 := hc.1 u⁻¹ r b
    simp only [adCoord_inv] at h2
    rw [← h2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [Finset.prod_mul_distrib]; ring
  · intro g Y _
    unfold lst_val
    let e : (Fin n → Fin M.dim) × (Fin n → LatticeSite) ≃ (Fin n → Fin M.dim) × (Fin n → LatticeSite) :=
      (Equiv.refl _).prodCongr (Equiv.piCongrRight fun _ => tCE g)
    rw [← e.tsum_eq fun p : (Fin n → Fin M.dim) × (Fin n → LatticeSite) => c.coeff p * ∏ i, Y (p.2 i, p.1 i)]
    refine tsum_congr fun p => ?_
    have h3 := hc.2 g p.2 p.1
    simp only [squareSym_eq_tC] at h3
    change c.coeff (p.1, p.2) * _ = c.coeff (p.1, fun i => tC g (p.2 i)) * ∏ i, Y (tC g (p.2 i), p.1 i)
    rw [h3]; rfl

/-- **The value of a square symmetric quadratic list is invariant.** -/
theorem lst_inv_qval (hT : IsLieFrame M T) (c : FullQuadCoeffSpace σ)
    (hsq : ∀ (g : Fin 8) (r s : LatticeSite), c.coeff (squareSym g r, squareSym g s) = c.coeff (r, s)) :
    LstInv T (lst_qval (M := M) c) := by
  constructor
  · intro u Y _
    unfold lst_qval
    refine tsum_congr fun rs => ?_
    congr 1
    exact sum_adAct_mul hT u (fun b => Y (rs.1, b)) fun b => Y (rs.2, b)
  · intro g Y _
    unfold lst_qval
    rw [← ((tCE g).prodCongr (tCE g)).tsum_eq fun rs : LatticeSite × LatticeSite => c.coeff rs * ∑ a, Y (rs.1, a) * Y (rs.2, a)]
    refine tsum_congr fun rs => ?_
    have h3 := hsq g rs.1 rs.2
    rw [squareSym_eq_tC, squareSym_eq_tC] at h3
    change c.coeff (rs.1, rs.2) * _ = c.coeff (tC g rs.1, tC g rs.2) * ∑ a, Y (tC g rs.1, a) * Y (tC g rs.2, a)
    rw [h3]; rfl

/-- The coefficients of the anchored logarithm are invariant. -/
theorem lst_inv_kFam {L : ℕ} [NeZero L] {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L}
    {τ σ β B r : ℝ} (hB : 0 ≤ B) (hr : 0 < r) (H : TorCtx M T L fam spec τ) (hσ : 0 ≤ σ) {s : DI M L σ β}
    {V : Fin 4 → Fam (Leg M.dim)} (hV : VertexOrders M T fam spec s τ B r V) (hl : s.l.IsInvariant T) (k : ℕ) :
    LstInv T fun Y => ((kFam L (planeCov fam s.h) V k).ev Y).1 :=
  ⟨fun u _ hY => kFam_ad hB hr H hσ hV hl u k hY.1, fun g _ hY => kFam_turn hB hr H hV hl g k hY.1⟩

end Inv

end PCMMassGap
