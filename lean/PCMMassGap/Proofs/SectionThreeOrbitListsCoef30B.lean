-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitListsPush30B
import Mathlib

/-!
# Section 3, the canonical orbit: the symmetrized coefficients of a family

`lst_sym F n x` is the symmetrized coefficient of a family `F` of monomials. `lst_coef_eq`: it equals `lst_coef P x`, if `F` represents
`P`. `lst_coef_polar`: polarization of `P` at `n` fields. `lst_coef_value`: `P` is the sum of its homogeneous parts.
`lst_coef_norm`: weighted norm.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

variable {d n : ℕ}

/-- A monomial with an order of its letters. -/
abbrev LstIdx (F : Fam (CLeg d)) (n : ℕ) : Type := Σ i : F.ι, (Fin (F.m i).length ≃ Fin n)

/-- The letters in this order. -/
def lst_th (F : Fam (CLeg d)) (n : ℕ) (p : LstIdx F n) (j : Fin n) : CLeg d := (F.m p.1).get (p.2.symm j)

/-- Coefficient, divided by the number of orders. -/
noncomputable def lst_cf (F : Fam (CLeg d)) (n : ℕ) (p : LstIdx F n) : RPair := ((n.factorial : ℝ))⁻¹ • F.a p.1

/-- **Symmetrized coefficients of a family.** -/
noncomputable def lst_sym (F : Fam (CLeg d)) (n : ℕ) (x : Fin n → CLeg d) : RPair := lst_push (lst_th F n) (lst_cf F n) x

lemma lst_prod_th (F : Fam (CLeg d)) (f : CLeg d → ℝ) (p : LstIdx F n) :
    ∏ j, f (lst_th F n p j) = mprod f (F.m p.1) := by
  rw [lst_mprod_eq, ← p.2.prod_comp]
  exact Finset.prod_congr rfl fun i _ => by unfold lst_th; rw [Equiv.symm_apply_apply]

lemma lst_card_le (N : ℕ) (S : Finset (Fin N ≃ Fin n)) : (S.card : ℝ) * ((n.factorial : ℝ))⁻¹ ≤ 1 := by
  have h1 : (S.card : ℝ) ≤ Fintype.card (Fin N ≃ Fin n) := by exact_mod_cast S.card_le_univ
  have h0 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [lst_card_equiv] at h1
  rw [← div_eq_mul_inv, div_le_one h0]
  refine h1.trans ?_
  split_ifs
  · exact le_rfl
  · exact h0.le

/-- Weighted sums over the orders. -/
lemma lst_idx_le {A B : ℝ} (hA : 0 ≤ A) {F : Fam (CLeg d)} {W : (Fin n → CLeg d) → ℝ} {W' : F.ι → ℝ}
    (hW : ∀ x, 0 < W x) (hW' : ∀ i, 0 ≤ W' i) (h : ∀ p : LstIdx F n, W (lst_th F n p) ≤ W' p.1)
    (hB : ∀ S : Finset F.ι, ∑ i ∈ S, pairNorm A (F.a i) * W' i ≤ B) (S : Finset (LstIdx F n)) :
    ∑ p ∈ S, pairNorm A (lst_cf F n p) * W (lst_th F n p) ≤ B := by
  have h0 : (0 : ℝ) ≤ ((n.factorial : ℝ))⁻¹ := by positivity
  refine sum_sigma_le_of_le (f := fun p : LstIdx F n => pairNorm A (lst_cf F n p) * W (lst_th F n p))
    (b := fun i => pairNorm A (F.a i) * W' i) (fun p => mul_nonneg (pairNorm_nonneg hA _) (hW _).le) (fun i S' => ?_) hB S
  have hp : 0 ≤ pairNorm A (F.a i) * W' i := mul_nonneg (pairNorm_nonneg hA _) (hW' i)
  calc _ ≤ ∑ _e ∈ S', ((n.factorial : ℝ))⁻¹ * (pairNorm A (F.a i) * W' i) := Finset.sum_le_sum fun e _ => by
        unfold lst_cf
        rw [pairNorm_smul, abs_of_nonneg h0, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h ⟨i, e⟩) (pairNorm_nonneg hA _)) h0
    _ = ((S'.card : ℝ) * ((n.factorial : ℝ))⁻¹) * (pairNorm A (F.a i) * W' i) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ _ := mul_le_of_le_one_left hp (lst_card_le _ S')

/-- Fields with one value. -/
lemma lst_delta_fld {x : CLeg d} (hx : x.1 ≠ 0) : LstFld fun l : CLeg d => if x = l then (1 : ℝ) else 0 := by
  refine ⟨⟨1, fun y => by dsimp only; split_ifs <;> simp⟩, fun a => ite_eq_right fun h => hx ?_⟩
  rw [h]

lemma LstFld.comb {y : Fin n → CLeg d → ℝ} (hy : ∀ j, LstFld (y j)) (t : Fin n → ℝ) :
    LstFld fun l => ∑ j, t j * y j l := by
  choose R hR using fun j => (hy j).1
  refine ⟨⟨∑ j, |t j| * R j, fun l => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)⟩, fun a => ?_⟩
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hR j l) (abs_nonneg _)
  · exact Finset.sum_eq_zero fun j _ => by rw [(hy j).2 a, mul_zero]

section Rep

variable {A ρ B : ℝ} {D : Finset ℕ} {F : Fam (CLeg d)} {P P' : (CLeg d → ℝ) → ℝ}

/-- Terms at a bounded field are summable. -/
lemma lst_term_summable (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hD : ∀ n ∈ D, n ≤ 6) (hF : F.NormLe A (cwt ρ) B)
    (hdeg : ∀ i, F.a i ≠ 0 → (F.m i).length ∈ D) {Y : CLeg d → ℝ} (hY : ∃ R : ℝ, ∀ y, |Y y| ≤ R) :
    Summable (F.term Y) := by
  obtain ⟨R, hR⟩ := hY
  have hR1 : (1 : ℝ) ≤ |R| + 1 := by linarith [abs_nonneg R]
  refine Summable.of_norm_bounded ((hF.summable hA fun y => (cwt_pos ρ y).le).mul_left ((|R| + 1) ^ 6)) fun i => ?_
  unfold Fam.term
  rw [norm_smul, Real.norm_eq_abs]
  by_cases ha : F.a i = 0
  · rw [ha, norm_zero, mul_zero, pairNorm_zero, zero_mul, mul_zero]
  · have h1 : |mprod Y (F.m i)| ≤ (|R| + 1) ^ 6 := by
      rw [abs_mprod]
      refine (mprod_le_mprod (fun _ => abs_nonneg _) (fun y => (hR y).trans (by linarith [le_abs_self R] : R ≤ |R| + 1)) _).trans ?_
      rw [mprod_const]
      exact pow_le_pow_right₀ hR1 (hD _ (hdeg i ha))
    have h2 : 1 ≤ mprod (cwt ρ) (F.m i) := one_le_mprod (fun y => one_le_cwt hρ y) _
    have h3 := pairNorm_nonneg hA (F.a i)
    exact mul_le_mul h1 ((norm_le_pairNorm hA _).trans (le_mul_of_one_le_right h3 h2)) (norm_nonneg _) (by positivity)

/-- The product weight. -/
noncomputable def lst_W (ρ : ℝ) (x : Fin n → CLeg d) : ℝ := ∏ j, cwt ρ (x j)

lemma lst_W_pos (x : Fin n → CLeg d) : 0 < lst_W ρ x := Finset.prod_pos fun _ _ => cwt_pos _ _

lemma lst_idx_W (hA : 0 ≤ A) (hF : F.NormLe A (cwt ρ) B) (S : Finset (LstIdx F n)) :
    ∑ p ∈ S, pairNorm A (lst_cf F n p) * lst_W ρ (lst_th F n p) ≤ B :=
  lst_idx_le hA lst_W_pos (fun i => (mprod_nonneg (fun y => (cwt_pos ρ y).le) (F.m i)))
    (fun p => (lst_prod_th F (cwt ρ) p).le) hF S

/-- A product of bounded fields is below the weight. -/
lemma lst_prod_bdd (hρ : 0 ≤ ρ) {y : Fin n → CLeg d → ℝ} (hy : ∀ j, ∃ R : ℝ, ∀ l, |y j l| ≤ R) :
    ∃ K : ℝ, ∀ x : Fin n → CLeg d, |∏ j, y j (x j)| ≤ K * lst_W ρ x := by
  choose R hR using hy
  refine ⟨∏ j, |R j|, fun x => ?_⟩
  unfold lst_W
  rw [Finset.abs_prod, ← Finset.prod_mul_distrib]
  gcongr with j _
  exact ((hR j _).trans (le_abs_self _)).trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_cwt hρ _))

/-- Sum over the symmetrized coefficients as a sum over the family. -/
lemma lst_sym_tsum (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hF : F.NormLe A (cwt ρ) B) {y : Fin n → CLeg d → ℝ}
    (hy : ∀ j, ∃ R : ℝ, ∀ l, |y j l| ≤ R) :
    (Summable fun x : Fin n → CLeg d => (∏ j, y j (x j)) • lst_sym F n x) ∧
      ∑' x : Fin n → CLeg d, (∏ j, y j (x j)) • lst_sym F n x =
        ∑' i, (((n.factorial : ℝ))⁻¹ * ∑ e : Fin (F.m i).length ≃ Fin n, ∏ j, y j ((F.m i).get (e.symm j))) • F.a i := by
  obtain ⟨K, hK⟩ := lst_prod_bdd (ρ := ρ) hρ hy
  obtain ⟨h1, h2, h3⟩ := lst_push_tsum hA (θ := lst_th F n) (c := lst_cf F n) lst_W_pos (lst_idx_W hA hF)
    (g := fun x => ∏ j, y j (x j)) hK
  refine ⟨h2, h3.trans ?_⟩
  rw [h1.tsum_sigma' fun i => Summable.of_finite]
  refine tsum_congr fun i => ?_
  rw [tsum_fintype, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold lst_cf lst_th
  rw [smul_smul, mul_comm]

/-- **Polarization.** -/
lemma lst_sym_polar (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hD : ∀ n ∈ D, n ≤ 6) (hF : F.NormLe A (cwt ρ) B)
    (hdeg : ∀ i, F.a i ≠ 0 → (F.m i).length ∈ D) (hval : ∀ Y, LstFld Y → F.ev Y = (P Y, P' Y))
    {y : Fin n → CLeg d → ℝ} (hy : ∀ j, LstFld (y j)) :
    (((n.factorial : ℝ))⁻¹ * ∑ k : Fin n → Fin 7, (∏ j, lst_w (k j)) * P (fun l => ∑ j, lst_node (k j) * y j l),
      ((n.factorial : ℝ))⁻¹ * ∑ k : Fin n → Fin 7, (∏ j, lst_w (k j)) * P' (fun l => ∑ j, lst_node (k j) * y j l)) =
        ∑' x : Fin n → CLeg d, (∏ j, y j (x j)) • lst_sym F n x := by
  rw [(lst_sym_tsum hA hρ hF fun j => (hy j).1).2]
  have hfl : ∀ k : Fin n → Fin 7, LstFld fun l => ∑ j, lst_node (k j) * y j l := fun k => LstFld.comb hy _
  have h1 : (((n.factorial : ℝ))⁻¹ * ∑ k : Fin n → Fin 7, (∏ j, lst_w (k j)) * P (fun l => ∑ j, lst_node (k j) * y j l),
      ((n.factorial : ℝ))⁻¹ * ∑ k : Fin n → Fin 7, (∏ j, lst_w (k j)) * P' (fun l => ∑ j, lst_node (k j) * y j l)) =
      ((n.factorial : ℝ))⁻¹ • ∑ k : Fin n → Fin 7, (∏ j, lst_w (k j)) • F.ev fun l => ∑ j, lst_node (k j) * y j l := by
    simp only [hval _ (hfl _)]
    ext
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum]
  have hs : ∀ k : Fin n → Fin 7, Summable fun i => (∏ j, lst_w (k j)) • F.term (fun l => ∑ j, lst_node (k j) * y j l) i :=
    fun k => (lst_term_summable hA hρ hD hF hdeg (hfl k).1).const_smul _
  rw [h1]
  unfold Fam.ev
  simp only [← tsum_const_smul'']
  rw [← Summable.tsum_finsetSum fun k _ => hs k, ← tsum_const_smul'']
  refine tsum_congr fun i => ?_
  by_cases ha : F.a i = 0
  · simp [Fam.term, ha]
  · rw [← lst_mono (F.m i) (hD _ (hdeg i ha)) y, ← smul_smul, Finset.sum_smul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by unfold Fam.term; rw [smul_smul]

open Classical in
/-- **The coefficient of the functional is the symmetrized coefficient of the family.** -/
theorem lst_coef_eq (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hD : ∀ n ∈ D, n ≤ 6) (hF : F.NormLe A (cwt ρ) B)
    (hdeg : ∀ i, F.a i ≠ 0 → (F.m i).length ∈ D) (hval : ∀ Y, LstFld Y → F.ev Y = (P Y, P' Y)) (x : Fin n → CLeg d) :
    (lst_coef P x, lst_coef P' x) = if ∀ j, (x j).1 ≠ 0 then lst_sym F n x else 0 := by
  unfold lst_coef
  split_ifs with hx
  · refine (lst_sym_polar hA hρ hD hF hdeg hval fun j => lst_delta_fld (hx j)).trans ?_
    rw [tsum_eq_single x]
    · simp
    · intro x' hx'
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hx'
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right fun h => hj h.symm), zero_smul]
  · rfl

lemma lst_prod_off {y : Fin n → CLeg d → ℝ} (hy : ∀ j, LstFld (y j)) {x : Fin n → CLeg d} (hx : ¬∀ j, (x j).1 ≠ 0) :
    ∏ j, y j (x j) = 0 := by
  push Not at hx
  obtain ⟨j, hj⟩ := hx
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  have := (hy j).2 (x j).2
  rwa [← hj] at this

lemma lst_smul_eq (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hD : ∀ n ∈ D, n ≤ 6) (hF : F.NormLe A (cwt ρ) B)
    (hdeg : ∀ i, F.a i ≠ 0 → (F.m i).length ∈ D) (hval : ∀ Y, LstFld Y → F.ev Y = (P Y, P' Y))
    {y : Fin n → CLeg d → ℝ} (hy : ∀ j, LstFld (y j)) (x : Fin n → CLeg d) :
    (∏ j, y j (x j)) • lst_sym F n x = ((∏ j, y j (x j)) * lst_coef P x, (∏ j, y j (x j)) * lst_coef P' x) := by
  have h1 := lst_coef_eq hA hρ hD hF hdeg hval x
  by_cases hx : ∀ j, (x j).1 ≠ 0
  · rw [ite_eq_left hx] at h1
    rw [← h1]; rfl
  · rw [lst_prod_off hy hx, zero_smul, zero_mul, zero_mul]; rfl

/-- **Polarization of the functional.** -/
theorem lst_coef_polar (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hD : ∀ n ∈ D, n ≤ 6) (h : LstRep D A ρ B P P')
    {y : Fin n → CLeg d → ℝ} (hy : ∀ j, LstFld (y j)) :
    HasSum (fun x : Fin n → CLeg d => (∏ j, y j (x j)) * lst_coef P x)
      (((n.factorial : ℝ))⁻¹ * ∑ k : Fin n → Fin 7, (∏ j, lst_w (k j)) * P fun l => ∑ j, lst_node (k j) * y j l) := by
  obtain ⟨F, hF, hdeg, hval⟩ := h
  have h1 := (lst_sym_tsum (n := n) hA hρ hF fun j => (hy j).1).1.hasSum
  rw [← lst_sym_polar hA hρ hD hF hdeg hval hy] at h1
  have h2 := h1.map (AddMonoidHom.fst ℝ ℝ) continuous_fst
  have h3 : (⇑(AddMonoidHom.fst ℝ ℝ) ∘ fun x => (∏ j, y j (x j)) • lst_sym F n x) =
      fun x => (∏ j, y j (x j)) * lst_coef P x := funext fun x => by
    rw [Function.comp_apply, lst_smul_eq hA hρ hD hF hdeg hval hy]; rfl
  rw [h3] at h2
  exact h2

/-- **The functional is the sum of its homogeneous parts.** -/
theorem lst_coef_value (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hD : ∀ n ∈ D, n ≤ 6) (h : LstRep D A ρ B P P')
    {Y : CLeg d → ℝ} (hY : LstFld Y) :
    P Y = ∑ n ∈ D, ∑' x : Fin n → CLeg d, (∏ j, Y (x j)) * lst_coef P x := by
  obtain ⟨F, hF, hdeg, hval⟩ := h
  have hs := lst_term_summable hA hρ hD hF hdeg hY.1
  have hG : ∀ n : ℕ, Summable fun i => (if (F.m i).length = n then (1 : ℝ) else 0) • F.term Y i := fun n =>
    Summable.of_norm_bounded hs.norm fun i => by split_ifs <;> simp
  have h1 : ∀ n : ℕ, ∑' x : Fin n → CLeg d, (∏ j, Y (x j)) * lst_coef P x =
      (∑' i, (if (F.m i).length = n then (1 : ℝ) else 0) • F.term Y i).1 := fun n => by
    have h2 := lst_sym_tsum (n := n) hA hρ hF (y := fun _ => Y) fun _ => hY.1
    have h3 := (h2.1.hasSum.map (AddMonoidHom.fst ℝ ℝ) continuous_fst).tsum_eq
    refine Eq.trans (tsum_congr fun x => ?_) (h3.trans ?_)
    · rw [Function.comp_apply, lst_smul_eq hA hρ hD hF hdeg hval (y := fun _ => Y) (fun _ => hY)]; rfl
    · rw [h2.2]
      refine congrArg Prod.fst (tsum_congr fun i => ?_)
      have h4 : ∀ e : Fin (F.m i).length ≃ Fin n, ∏ j, Y ((F.m i).get (e.symm j)) = mprod Y (F.m i) := fun e =>
        lst_prod_th F Y ⟨i, e⟩
      have h5 : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      simp only [h4]
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, lst_card_equiv]
      unfold Fam.term
      split_ifs
      · rw [← mul_assoc, inv_mul_cancel₀ h5, one_mul, one_smul]
      · simp
  simp only [h1]
  rw [← Prod.fst_sum, ← Summable.tsum_finsetSum fun n _ => hG n, ← show (F.ev Y).1 = P Y by rw [hval Y hY]]
  refine congrArg Prod.fst (tsum_congr fun i => ?_)
  rw [← Finset.sum_smul, Finset.sum_ite_eq]
  by_cases ha : F.a i = 0
  · simp [Fam.term, ha]
  · rw [ite_eq_left (hdeg i ha), one_smul]

/-- **Weighted norm of the coefficients.** -/
theorem lst_coef_norm (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hD : ∀ n ∈ D, n ≤ 6) (hF : F.NormLe A (cwt ρ) B)
    (hdeg : ∀ i, F.a i ≠ 0 → (F.m i).length ∈ D) (hval : ∀ Y, LstFld Y → F.ev Y = (P Y, P' Y))
    {B' : ℝ} {W : (Fin n → CLeg d) → ℝ} {W' : F.ι → ℝ} (hW : ∀ x, 0 < W x) (hW' : ∀ i, 0 ≤ W' i)
    (hWW : ∀ p : LstIdx F n, W (lst_th F n p) ≤ W' p.1)
    (hB' : ∀ S : Finset F.ι, ∑ i ∈ S, pairNorm A (F.a i) * W' i ≤ B') (S : Finset (Fin n → CLeg d)) :
    ∑ x ∈ S, pairNorm A (lst_coef P x, lst_coef P' x) * W x ≤ B' := by
  refine le_trans (Finset.sum_le_sum fun x _ => ?_)
    (lst_push_sum_le hA hW (lst_idx_le hA hW hW' hWW hB') S)
  rw [lst_coef_eq hA hρ hD hF hdeg hval x]
  split_ifs
  · exact le_rfl
  · rw [pairNorm_zero, zero_mul]; exact mul_nonneg (pairNorm_nonneg hA _) (hW x).le

end Rep

end PCMMassGap
