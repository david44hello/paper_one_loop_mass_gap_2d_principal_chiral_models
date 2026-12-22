-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitListsCoef30B
public import PCMMassGap.Proofs.SectionThreeOrbitListsIso30B
import Mathlib

/-!
# Section 3, the canonical orbit: color lists of a polynomial functional

Norm, value and invariance of `lst_color M n σ P`, and the list of the value of a given list.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-! ### 1. Weights -/

/-- The letters as an equivalence. -/
def lst_letE (n d : ℕ) : ((Fin n → Fin d) × (Fin n → LatticeSite)) ≃ (Fin n → CLeg d) where
  toFun := lst_let
  invFun x := (fun i => (x i).2, fun i => (x i).1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The path weight as a function of the letters. -/
noncomputable def lst_pw (σ : ℝ) {n d : ℕ} (x : Fin n → CLeg d) : ℝ := pathWeight σ (pathParam fun i => (x i).1)

lemma lst_pw_pos (σ : ℝ) {n d : ℕ} (x : Fin n → CLeg d) : 0 < lst_pw σ x := pathWeight_pathParam_pos σ _

lemma lst_latDist_zero (y : LatticeSite) : latDist 0 y = ((|y.1| + |y.2| : ℤ) : ℝ) := by
  unfold latDist; simp

lemma lst_W_eq (ρ : ℝ) {n d : ℕ} (x : Fin n → CLeg d) :
    lst_W ρ x = Real.exp (ρ * (pathParam (fun i => (x i).1) - 1)) := by
  unfold lst_W cwt pathParam
  rw [← Real.exp_sum, ← Finset.mul_sum, add_sub_cancel_left]
  simp only [lst_latDist_zero]

lemma lst_sq_le {δ s : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) : (2 + s) ^ 2 ≤ (2 + 2 / δ) ^ 2 * Real.exp (δ * s) := by
  have h1 : 1 + δ * s / 2 ≤ Real.exp (δ * s / 2) := by linarith [Real.add_one_le_exp (δ * s / 2)]
  have h2 : 2 + s ≤ (2 + 2 / δ) * (1 + δ * s / 2) := by
    have : (2 + 2 / δ) * (1 + δ * s / 2) = 2 + 2 / δ + δ * s + s := by field_simp; ring
    rw [this]; have := div_pos two_pos hδ; have := mul_nonneg hδ.le hs; linarith
  have h3 : 2 + s ≤ (2 + 2 / δ) * Real.exp (δ * s / 2) := h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  calc _ ≤ ((2 + 2 / δ) * Real.exp (δ * s / 2)) ^ 2 := pow_le_pow_left₀ (by linarith) h3 2
    _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

lemma lst_pathWeight_le {σ ρ : ℝ} (hσρ : σ < ρ) {s : ℝ} (hs : 0 ≤ s) :
    pathWeight σ (1 + s) ≤ Real.exp σ * (2 + 2 / (ρ - σ)) ^ 2 * Real.exp (ρ * s) := by
  have h1 := lst_sq_le (sub_pos.mpr hσρ) hs
  unfold pathWeight
  rw [show (1 : ℝ) + (1 + s) = 2 + s by ring]
  calc _ ≤ Real.exp (σ * (1 + s)) * ((2 + 2 / (ρ - σ)) ^ 2 * Real.exp ((ρ - σ) * s)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = (2 + 2 / (ρ - σ)) ^ 2 * (Real.exp (σ * (1 + s)) * Real.exp ((ρ - σ) * s)) := by ring
    _ = (2 + 2 / (ρ - σ)) ^ 2 * (Real.exp σ * Real.exp (ρ * s)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
    _ = _ := by ring

/-- Constant of the change of weights. -/
noncomputable def lst_C (σ ρ : ℝ) : ℝ := Real.exp σ * (2 + 2 / (ρ - σ)) ^ 2

lemma one_le_lst_C {σ ρ : ℝ} (hσ : 0 ≤ σ) (hσρ : σ < ρ) : 1 ≤ lst_C σ ρ := by
  unfold lst_C
  have h1 := Real.one_le_exp hσ
  have h2 : 0 < 2 / (ρ - σ) := div_pos two_pos (sub_pos.mpr hσρ)
  have h3 : (1 : ℝ) ≤ (2 + 2 / (ρ - σ)) ^ 2 := one_le_pow₀ (by linarith)
  exact one_le_mul_of_one_le_of_one_le h1 h3

lemma lst_pw_le {σ ρ : ℝ} (hσρ : σ < ρ) {n d : ℕ} (x : Fin n → CLeg d) : lst_pw σ x ≤ lst_C σ ρ * lst_W ρ x := by
  rw [lst_W_eq]
  have h := lst_pathWeight_le hσρ (s := pathParam (fun i => (x i).1) - 1) (by linarith [pathParam_ge_one fun i => (x i).1])
  rwa [add_sub_cancel] at h

lemma lst_W_le_pw {σ : ℝ} (hσ : 0 ≤ σ) {n d : ℕ} (x : Fin n → CLeg d) : lst_W σ x ≤ lst_pw σ x := by
  rw [lst_W_eq]
  unfold lst_pw pathWeight
  have h1 := pathParam_ge_one fun i => (x i).1
  have h2 : (1 : ℝ) ≤ (1 + pathParam fun i => (x i).1) ^ 2 := one_le_pow₀ (by linarith)
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hσ)).trans
    (le_mul_of_one_le_right (Real.exp_pos _).le h2)

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {n : ℕ} {σ ρ A B β : ℝ}
  {D : Finset ℕ} {P P' : (CLeg M.dim → ℝ) → ℝ}

/-! ### 2. Coefficients of the lists -/

/-- The weighted sums of a pair of functionals. -/
def LstBd (n : ℕ) (σ A β : ℝ) (P P' : (CLeg M.dim → ℝ) → ℝ) : Prop :=
  ∀ S : Finset (Fin n → CLeg M.dim), ∑ x ∈ S, pairNorm A (lst_coef P x, lst_coef P' x) * lst_pw σ x ≤ β

lemma LstBd.sum_let (h : LstBd n σ A β P P') (S : Finset ((Fin n → Fin M.dim) × (Fin n → LatticeSite))) :
    ∑ p ∈ S, pairNorm A (lst_coef P (lst_let p), lst_coef P' (lst_let p)) * pathWeight σ (pathParam p.2) ≤ β := by
  have h1 := h (S.map (lst_letE n M.dim).toEmbedding)
  rw [Finset.sum_map] at h1
  exact h1

lemma LstBd.summable (hA : 0 ≤ A) (h : LstBd n σ A β P P') :
    (Summable fun p : (Fin n → Fin M.dim) × (Fin n → LatticeSite) =>
      |lst_coef P (lst_let p)| * pathWeight σ (pathParam p.2)) ∧
    Summable fun p : (Fin n → Fin M.dim) × (Fin n → LatticeSite) =>
      |lst_coef P' (lst_let p)| * pathWeight σ (pathParam p.2) := by
  have hw : ∀ p : (Fin n → Fin M.dim) × (Fin n → LatticeSite), 0 ≤ pathWeight σ (pathParam p.2) := fun p =>
    (pathWeight_pathParam_pos σ p.2).le
  constructor
  · refine summable_of_sum_le (fun p => mul_nonneg (abs_nonneg _) (hw p)) fun S =>
      le_trans (Finset.sum_le_sum fun p _ => ?_) (h.sum_let S)
    exact mul_le_mul_of_nonneg_right ((norm_fst_le (lst_coef P (lst_let p), lst_coef P' (lst_let p))).trans
      (norm_le_pairNorm hA _)) (hw p)
  · refine summable_of_sum_le (fun p => mul_nonneg (abs_nonneg _) (hw p)) fun S =>
      le_trans (Finset.sum_le_sum fun p _ => ?_) (h.sum_let S)
    exact mul_le_mul_of_nonneg_right ((norm_snd_le (lst_coef P (lst_let p), lst_coef P' (lst_let p))).trans
      (norm_le_pairNorm hA _)) (hw p)

lemma lst_color_coeff_of (h : Summable fun p : (Fin n → Fin M.dim) × (Fin n → LatticeSite) =>
    |lst_coef P (lst_let p)| * pathWeight σ (pathParam p.2)) (p : (Fin n → Fin M.dim) × (Fin n → LatticeSite)) :
    (lst_color M n σ P).coeff p = lst_coef P (lst_let p) := by
  unfold lst_color
  rw [dite_eq_left h]

lemma LstBd.color (hA : 0 ≤ A) (h : LstBd n σ A β P P') (S : Finset ((Fin n → Fin M.dim) × (Fin n → LatticeSite))) :
    ∑ p ∈ S, pairNorm A ((lst_color M n σ P).coeff p, (lst_color M n σ P').coeff p) *
      pathWeight σ (pathParam p.2) ≤ β := by
  simp only [lst_color_coeff_of (h.summable hA).1, lst_color_coeff_of (h.summable hA).2]
  exact h.sum_let S

/-- A representation gives the weighted sums. -/
lemma lst_bd_of_rep (hσ : 0 ≤ σ) (hσρ : σ < ρ) (hD : ∀ n ∈ D, n ≤ 6) (hA : 0 ≤ A) (h : LstRep D A ρ B P P') (n : ℕ) :
    LstBd n σ A (lst_C σ ρ * B) P P' := by
  obtain ⟨F, hF, hdeg, hval⟩ := h
  have hC : 0 ≤ lst_C σ ρ := by linarith [one_le_lst_C hσ hσρ]
  refine lst_coef_norm hA (hσ.trans hσρ.le) hD hF hdeg hval (W' := fun i => lst_C σ ρ * mprod (cwt ρ) (F.m i))
    (lst_pw_pos σ) (fun i => mul_nonneg hC (mprod_nonneg (fun y => (cwt_pos ρ y).le) _)) (fun p => ?_) fun S => ?_
  · refine (lst_pw_le hσρ _).trans (le_of_eq ?_)
    rw [← lst_prod_th F (cwt ρ) p]; rfl
  · calc _ = lst_C σ ρ * ∑ i ∈ S, pairNorm A (F.a i) * mprod (cwt ρ) (F.m i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hF S) hC

/-- **The coefficients of the list.** -/
lemma lst_color_coeff (hσ : 0 ≤ σ) (hσρ : σ < ρ) (hD : ∀ n ∈ D, n ≤ 6) (hA : 0 ≤ A) (h : LstRep D A ρ B P P') (n : ℕ)
    (p : (Fin n → Fin M.dim) × (Fin n → LatticeSite)) : (lst_color M n σ P).coeff p = lst_coef P (lst_let p) :=
  lst_color_coeff_of ((lst_bd_of_rep hσ hσρ hD hA h n).summable hA).1 p

/-- **Value of the lists.** -/
theorem lst_color_value (hσ : 0 ≤ σ) (hσρ : σ < ρ) (hD : ∀ n ∈ D, n ≤ 6) (hA : 0 ≤ A) (h : LstRep D A ρ B P P')
    {Y : CLeg M.dim → ℝ} (hY : LstFld Y) : P Y = ∑ n ∈ D, lst_val (lst_color M n σ P) Y := by
  rw [lst_coef_value hA (hσ.trans hσρ.le) hD h hY]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold lst_val
  rw [← (lst_letE n M.dim).tsum_eq]
  refine tsum_congr fun p => ?_
  rw [lst_color_coeff hσ hσρ hD hA h, mul_comm]; rfl

/-! ### 3. Invariance -/

lemma lst_cAd_fld (hT : IsLieFrame M T) (u : M.G) {Y : CLeg M.dim → ℝ} (hY : LstFld Y) : LstFld (cAd T u Y) := by
  obtain ⟨⟨R, hR⟩, h0⟩ := hY
  refine ⟨⟨M.dim * R, fun y => abs_adAct_le hT u (fun b => hR _) _⟩, fun a => ?_⟩
  unfold cAd adAct
  exact Finset.sum_eq_zero fun b _ => by simp only [h0, mul_zero]

lemma lst_cSq_fld (g : Fin 8) {d : ℕ} {Y : CLeg d → ℝ} (hY : LstFld Y) : LstFld (cSq g Y) := by
  obtain ⟨⟨R, hR⟩, h0⟩ := hY
  refine ⟨⟨R, fun y => hR _⟩, fun a => ?_⟩
  unfold cSq
  simp only [tC_zero, h0]

/-- **The coefficients are invariant under the adjoint action.** -/
theorem lst_coef_ad (hT : IsLieFrame M T) (hρ : 0 ≤ ρ) (hD : ∀ n ∈ D, n ≤ 6) (hA : 0 ≤ A) (h : LstRep D A ρ B P P')
    (hP : LstInv T P) (u : M.G) (r : Fin n → LatticeSite) (a : Fin n → Fin M.dim) :
    ∑ b : Fin n → Fin M.dim, (∏ i, adCoord M T u (a i) (b i)) * lst_coef P (lst_let (b, r)) =
      lst_coef P (lst_let (a, r)) := by
  classical
  by_cases hr : ∀ j, r j ≠ 0
  · let δ : Fin n → CLeg M.dim → ℝ := fun j l => if lst_let (a, r) j = l then 1 else 0
    have hδ : ∀ j, LstFld (δ j) := fun j => lst_delta_fld (hr j)
    let y : Fin n → CLeg M.dim → ℝ := fun j => cAd T u⁻¹ (δ j)
    have hy : ∀ j, LstFld (y j) := fun j => lst_cAd_fld hT _ (hδ j)
    have hyv : ∀ j (s : LatticeSite) (b : Fin M.dim), y j (s, b) = if r j = s then adCoord M T u (a j) b else 0 := by
      intro j s b
      change ∑ c, adCoord M T u⁻¹ b c * (if ((r j, a j) : CLeg M.dim) = (s, c) then (1 : ℝ) else 0) = _
      simp only [Prod.mk.injEq, adCoord_inv]
      by_cases hs : r j = s
      · simp [hs]
      · simp [hs]
    have h1 := (lst_coef_polar hA hρ hD h hy).tsum_eq
    have h2 : ∀ k : Fin n → Fin 7, P (fun l => ∑ j, lst_node (k j) * y j l) =
        P (fun l => ∑ j, lst_node (k j) * δ j l) := fun k => by
      rw [← hP.ad u⁻¹ _ (LstFld.comb hδ fun j => lst_node (k j))]
      congr 1
      funext l
      change ∑ j, lst_node (k j) * ∑ c, adCoord M T u⁻¹ l.2 c * δ j (l.1, c) =
        ∑ c, adCoord M T u⁻¹ l.2 c * ∑ j, lst_node (k j) * δ j (l.1, c)
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [h2] at h1
    have h3 : lst_coef P (lst_let (a, r)) = ((n.factorial : ℝ))⁻¹ * ∑ k : Fin n → Fin 7, (∏ j, lst_w (k j)) *
        P (fun l => ∑ j, lst_node (k j) * δ j l) := by
      unfold lst_coef
      rw [ite_eq_left (show ∀ j, (lst_let (a, r) j).1 ≠ 0 from hr)]; rfl
    rw [h3, ← h1, ← (lst_letE n M.dim).tsum_eq, ← tsum_fintype (L := .unconditional _)]
    have hinj : Function.Injective fun b : Fin n → Fin M.dim => ((b, r) : (Fin n → Fin M.dim) × (Fin n → LatticeSite)) :=
      fun b b' h => congrArg Prod.fst h
    refine Eq.trans (tsum_congr fun b => ?_) (hinj.tsum_eq fun p hp => ?_)
    · change _ = (∏ j, y j (r j, b j)) * _
      simp only [hyv, ite_true]; rfl
    · by_contra hne
      refine hp ?_
      have hpr : p.2 ≠ r := fun h => hne ⟨p.1, by rw [← h]⟩
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hpr
      change (∏ j, y j (p.2 j, p.1 j)) * _ = 0
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hyv, ite_eq_right fun h => hj h.symm]), zero_mul]
  · have h0 : ∀ b : Fin n → Fin M.dim, lst_coef P (lst_let (b, r)) = 0 := fun b => ite_eq_right hr
    simp only [h0, mul_zero, Finset.sum_const_zero]

/-- **The coefficients are invariant under the square group.** -/
theorem lst_coef_sq (hP : LstInv T P) (g : Fin 8) (x : Fin n → CLeg M.dim) :
    lst_coef P (fun j => (tC g (x j).1, (x j).2)) = lst_coef P x := by
  have h0 : ∀ z : LatticeSite, tC g z = 0 ↔ z = 0 := fun z =>
    ⟨fun h => by rw [← tC_inv g z, h, tC_zero], fun h => by rw [h, tC_zero]⟩
  unfold lst_coef
  by_cases hx : ∀ j, (x j).1 ≠ 0
  · have hx' : ∀ j, tC g (x j).1 ≠ 0 := fun j h => hx j ((h0 _).mp h)
    rw [ite_eq_left hx, ite_eq_left hx']
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    have h1 : LstFld (lst_fld (fun j => lst_node (k j)) x) := LstFld.comb (fun j => lst_delta_fld (hx j)) _
    rw [← hP.sq (gInv g) _ h1]
    congr 1
    funext l
    unfold lst_fld cSq
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have h2 : ((tC g (x j).1, (x j).2) = l) ↔ x j = (tC (gInv g) l.1, l.2) := by
      constructor
      · rintro rfl; simp only [tC_inv]
      · intro h; rw [h]; simp only [tC_inv']
    simp only [h2]
  · rw [ite_eq_right hx, ite_eq_right fun h => hx fun j h' => h j ((h0 _).mpr h')]

/-- **Invariance of the lists.** -/
theorem lst_color_inv (hT : IsLieFrame M T) (hσ : 0 ≤ σ) (hσρ : σ < ρ) (hD : ∀ n ∈ D, n ≤ 6) (hA : 0 ≤ A)
    (h : LstRep D A ρ B P P') (hP : LstInv T P) (n : ℕ) : (lst_color M n σ P).IsInvariant T := by
  constructor
  · intro g r a
    simp only [lst_color_coeff hσ hσρ hD hA h]
    exact lst_coef_ad hT (hσ.trans hσρ.le) hD hA h hP g r a
  · intro g r a
    simp only [lst_color_coeff hσ hσρ hD hA h, squareSym_eq_tC]
    exact lst_coef_sq hP g (lst_let (a, r))

/-- An invariant polynomial has no linear part. -/
theorem lst_color_one (hT : IsLieFrame M T) (hσ : 0 ≤ σ) (hσρ : σ < ρ) (hD : ∀ n ∈ D, n ≤ 6) (hA : 0 ≤ A)
    (h : LstRep D A ρ B P P') (hP : LstInv T P) (Y : CLeg M.dim → ℝ) : lst_val (lst_color M 1 σ P) Y = 0 := by
  have h1 : ∀ (r : Fin 1 → LatticeSite), (fun a : Fin M.dim => lst_coef P (lst_let (fun _ : Fin 1 => a, r))) = 0 := by
    intro r
    refine lst_iso_one hT _ fun u v => ?_
    have h2 : ∀ a : Fin M.dim, ∑ b, adCoord M T u⁻¹ a b * lst_coef P (lst_let (fun _ : Fin 1 => b, r)) =
        lst_coef P (lst_let (fun _ : Fin 1 => a, r)) := fun a => by
      rw [← lst_coef_ad hT (hσ.trans hσρ.le) hD hA h hP u⁻¹ r fun _ => a, ← (Equiv.funUnique (Fin 1) (Fin M.dim)).symm.sum_comp]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Fin.prod_univ_one]; rfl
    unfold adAct
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← h2 b, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [adCoord_inv]; ring
  unfold lst_val
  refine (tsum_congr fun p => ?_).trans tsum_zero
  have h3 : p.1 = fun _ => p.1 0 := funext fun i => by rw [Subsingleton.elim i 0]
  have h4 := congrFun (h1 p.2) (p.1 0)
  rw [lst_color_coeff hσ hσρ hD hA h, show p = (p.1, p.2) from rfl, h3]
  dsimp only at h4 ⊢
  rw [h4]; simp

end PCMMassGap
