-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitRed30B
import Mathlib

/-!
# Section 3, the canonical orbit: Taylor coefficients as numbers

`tc F j U` is the coefficient of `t ^ j` of `F (t U)` through order six. Every family that represents `F` has these values. The
coefficients are additive and inherit the symmetries of `F`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

section Tc

variable {d : ℕ}

/-- The function has a Taylor expansion through order six with bounded coefficients. -/
def HasT (F : (CLeg d → ℝ) → ℝ) : Prop :=
  ∃ (P : ℕ → Fam (CLeg d)) (B r : ℝ), 0 < r ∧ r ≤ 1 ∧ TayAt 0 (cwt 0) 6 r B (fun Y => (F Y, F Y)) P

open Classical in
/-- **Taylor coefficient of order `j`.** -/
noncomputable def tc (F : (CLeg d → ℝ) → ℝ) (j : ℕ) (U : CLeg d → ℝ) : ℝ :=
  if h : HasT F then ((h.choose j).ev U).1 else 0

/-- Expansion of a component of a represented function at one field. -/
lemma TayAt.char {A r B : ℝ} {w : CLeg d → ℝ} {F : (CLeg d → ℝ) → RPair} {P : ℕ → Fam (CLeg d)}
    (h : TayAt A w 6 r B F P) (hw : ∀ x, 1 ≤ w x) (hr : 0 < r) (hr1 : r ≤ 1) (π : RPair →ₗ[ℝ] ℝ)
    (hπ : ∀ x, |π x| ≤ ‖x‖) {R : ℝ} (hR : 1 ≤ R) {U : CLeg d → ℝ} (hU : ∀ y, |U y| ≤ R) :
    ∀ t, 0 < t → t * R ≤ r → |π (F fun y => t * U y) - ∑ j ∈ Finset.range 7, t ^ j * π ((P j).ev U)| ≤
      B * R ^ 7 * t ^ 7 := fun t ht htr => by
  have hsz : ∀ y, |t * U y| ≤ t * R := fun y => by
    rw [abs_mul, abs_of_pos ht]; exact mul_le_mul_of_nonneg_left (hU y) ht.le
  have htR : 0 ≤ t * R := by positivity
  have h1 := h.rem (fun y => t * U y) (t * R) htR (htr.trans hr1) (fun y => (hsz y).trans htr)
    fun y => (hsz y).trans (le_mul_of_one_le_right htR (hw y))
  have h2 := (hπ _).trans h1
  rw [map_sub, map_sum] at h2
  have h3 : ∀ j ∈ Finset.range (6 + 1), π ((P j).ev fun y => t * U y) = t ^ j * π ((P j).ev U) := fun j _ => by
    rw [Fam.ev_smul_field (h.homog j), map_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl h3] at h2
  refine h2.trans (le_of_eq ?_)
  rw [mul_pow]; ring

lemma abs_fst_le (x : RPair) : |(LinearMap.fst ℝ ℝ ℝ) x| ≤ ‖x‖ := norm_fst_le x
lemma abs_snd_le (x : RPair) : |(LinearMap.snd ℝ ℝ ℝ) x| ≤ ‖x‖ := norm_snd_le x

/-- The coefficients expand the function. -/
lemma tc_char {F : (CLeg d → ℝ) → ℝ} (h : HasT F) {U : CLeg d → ℝ} (hU : ∃ R : ℝ, ∀ y, |U y| ≤ R) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t, 0 < t → t ≤ t₀ →
      |F (fun y => t * U y) - ∑ j ∈ Finset.range 7, t ^ j * tc F j U| ≤ C * t ^ 7 := by
  obtain ⟨R, hR⟩ := hU
  have hR1 : 1 ≤ |R| + 1 := by linarith [abs_nonneg R]
  obtain ⟨B, r, hr, hr1, hT⟩ := h.choose_spec
  refine ⟨B * (|R| + 1) ^ 7, r / (|R| + 1), div_pos hr (by linarith), fun t ht htt => ?_⟩
  have h1 := hT.char (fun y => one_le_cwt le_rfl y) hr hr1 (LinearMap.fst ℝ ℝ ℝ) abs_fst_le hR1
    (fun y => (hR y).trans (by linarith [le_abs_self R])) t ht ((le_div_iff₀ (by linarith)).mp htt)
  have h2 : ∀ j, tc F j U = (LinearMap.fst ℝ ℝ ℝ) ((h.choose j).ev U) := fun j => by
    unfold tc; rw [dite_eq_left h]; rfl
  simp only [h2]
  exact h1

/-- The coefficients are determined by the expansion. -/
lemma tc_unique {F : (CLeg d → ℝ) → ℝ} (h : HasT F) {U : CLeg d → ℝ} (hU : ∃ R : ℝ, ∀ y, |U y| ≤ R) {c : ℕ → ℝ}
    {C t₀ : ℝ} (ht₀ : 0 < t₀) (hc : ∀ t, 0 < t → t ≤ t₀ →
      |F (fun y => t * U y) - ∑ j ∈ Finset.range 7, t ^ j * c j| ≤ C * t ^ 7) {j : ℕ} (hj : j ≤ 6) : tc F j U = c j := by
  obtain ⟨C', t₁, ht₁, h1⟩ := tc_char h hU
  have h2 := coeffs_zero_of_order (J := 6) (k := 7) (fun j => tc F j U - c j) (t₀ := min t₀ t₁) (C := C + C')
    (lt_min ht₀ ht₁) (fun t ht htt => by
      have e1 := hc t ht (htt.trans (min_le_left _ _))
      have e2 := h1 t ht (htt.trans (min_le_right _ _))
      have e3 : ∑ j ∈ Finset.range (6 + 1), t ^ j * (tc F j U - c j) =
          (F (fun y => t * U y) - ∑ j ∈ Finset.range 7, t ^ j * c j) -
            (F (fun y => t * U y) - ∑ j ∈ Finset.range 7, t ^ j * tc F j U) := by
        rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e3]
      exact (abs_sub _ _).trans ((add_le_add e1 e2).trans (le_of_eq (by ring)))) j (by omega) hj
  exact sub_eq_zero.mp h2

/-- **Every representing family has these values.** -/
lemma tc_eq {A r B : ℝ} {w : CLeg d → ℝ} {F : (CLeg d → ℝ) → RPair} {P : ℕ → Fam (CLeg d)}
    (h : TayAt A w 6 r B F P) (hw : ∀ x, 1 ≤ w x) (hr : 0 < r) (hr1 : r ≤ 1) (π : RPair →ₗ[ℝ] ℝ)
    (hπ : ∀ x, |π x| ≤ ‖x‖) {G : (CLeg d → ℝ) → ℝ} (hG : HasT G) (hFG : ∀ Y, π (F Y) = G Y) {U : CLeg d → ℝ}
    (hU : ∃ R : ℝ, ∀ y, |U y| ≤ R) {j : ℕ} (hj : j ≤ 6) : π ((P j).ev U) = tc G j U := by
  have hU' := hU
  obtain ⟨R, hR⟩ := hU
  have hR1 : 1 ≤ |R| + 1 := by linarith [abs_nonneg R]
  refine (tc_unique hG hU' (c := fun j => π ((P j).ev U)) (t₀ := r / (|R| + 1)) (C := B * (|R| + 1) ^ 7)
    (div_pos hr (by linarith)) (fun t ht htt => ?_) hj).symm
  rw [← hFG]
  exact h.char hw hr hr1 π hπ hR1 (fun y => (hR y).trans (by linarith [le_abs_self R])) t ht
    ((le_div_iff₀ (by linarith)).mp htt)

/-- A uniform expansion with an index gives an expansion of each member. -/
lemma hasT_of_UT {X : Type} {A : X → ℝ} {hA : ∀ x, 0 ≤ A x} {ρ : ℝ} {hρ : 0 ≤ ρ} {F : X → (CLeg d → ℝ) → RPair}
    (h : UT (cfr d A hA hρ) 6 F) {G : (CLeg d → ℝ) → ℝ} {x : X} (hFG : ∀ Y, F x Y = (G Y, G Y)) : HasT G := by
  obtain ⟨B, r, hB, hr, hr1, h1⟩ := h
  obtain ⟨P, hP⟩ := h1 x
  have h2 : F x = fun Y => (G Y, G Y) := funext hFG
  rw [h2] at hP
  have h0 : ∀ y : RPair, pairNorm 0 y ≤ pairNorm (A x) y := fun y => by
    unfold pairNorm; have := mul_nonneg (hA x) (abs_nonneg (y.1 - y.2)); linarith
  have hw : ∀ y : CLeg d, cwt 0 y ≤ cwt ρ y := fun y => Real.exp_le_exp.mpr (by
    rw [zero_mul]; exact mul_nonneg hρ (latDist_nonneg_oc _ _))
  refine ⟨P, B, r, hr, hr1, ⟨hP.homog, fun j hj S => ?_, fun ζ s hs hs1 h3 h4 => ?_⟩⟩
  · refine (Finset.sum_le_sum fun i _ => ?_).trans (hP.norm j hj S)
    exact mul_le_mul (h0 _) (mprod_le_mprod (fun y => (cwt_pos 0 y).le) hw _)
      (mprod_nonneg (fun y => (cwt_pos 0 y).le) _) (pairNorm_nonneg (hA x) _)
  · exact hP.rem ζ s hs hs1 h3 fun y => (h4 y).trans (mul_le_mul_of_nonneg_left (hw y) hs)

variable {F G : (CLeg d → ℝ) → ℝ}

lemma HasT.add (hF : HasT F) (hG : HasT G) : HasT fun Y => F Y + G Y := by
  obtain ⟨P, B, r, hr, hr1, h1⟩ := hF
  obtain ⟨P', B', r', hr', hr1', h2⟩ := hG
  obtain ⟨Q, hQ⟩ := Tay.add le_rfl (fun y => one_le_cwt le_rfl y) ((min_le_left _ _).trans hr1)
    (⟨P, h1.mono le_rfl (min_le_left r r')⟩ : Tay 0 (cwt 0) 6 (min r r') B _)
    (⟨P', h2.mono le_rfl (min_le_right r r')⟩ : Tay 0 (cwt 0) 6 (min r r') B' _)
  exact ⟨Q, _, _, lt_min hr hr', (min_le_left _ _).trans hr1, hQ⟩

lemma HasT.smul (c : ℝ) (hF : HasT F) : HasT fun Y => c * F Y := by
  obtain ⟨P, B, r, hr, hr1, h1⟩ := hF
  obtain ⟨Q, hQ⟩ := Tay.smul (A := 0) (w := cwt 0) (c := (c, c)) (b := |c|) le_rfl (fun y => (cwt_pos 0 y).le)
    (pairNorm_diag c).le (⟨P, h1⟩ : Tay 0 (cwt 0) 6 r B _)
  exact ⟨Q, _, r, hr, hr1, hQ⟩

lemma tc_add (hF : HasT F) (hG : HasT G) {U : CLeg d → ℝ} (hU : ∃ R : ℝ, ∀ y, |U y| ≤ R) {j : ℕ} (hj : j ≤ 6) :
    tc (fun Y => F Y + G Y) j U = tc F j U + tc G j U := by
  obtain ⟨C, t₀, ht₀, h1⟩ := tc_char hF hU
  obtain ⟨C', t₁, ht₁, h2⟩ := tc_char hG hU
  refine tc_unique (hF.add hG) hU (c := fun j => tc F j U + tc G j U) (lt_min ht₀ ht₁) (C := C + C')
    (fun t ht htt => ?_) hj
  have e1 := h1 t ht (htt.trans (min_le_left _ _))
  have e2 := h2 t ht (htt.trans (min_le_right _ _))
  have e3 : F (fun y => t * U y) + G (fun y => t * U y) - ∑ j ∈ Finset.range 7, t ^ j * (tc F j U + tc G j U) =
      (F (fun y => t * U y) - ∑ j ∈ Finset.range 7, t ^ j * tc F j U) +
        (G (fun y => t * U y) - ∑ j ∈ Finset.range 7, t ^ j * tc G j U) := by
    simp only [mul_add, Finset.sum_add_distrib]; ring
  rw [e3]
  exact (abs_add_le _ _).trans ((add_le_add e1 e2).trans (le_of_eq (by ring)))

lemma tc_smul (c : ℝ) (hF : HasT F) {U : CLeg d → ℝ} (hU : ∃ R : ℝ, ∀ y, |U y| ≤ R) {j : ℕ} (hj : j ≤ 6) :
    tc (fun Y => c * F Y) j U = c * tc F j U := by
  obtain ⟨C, t₀, ht₀, h1⟩ := tc_char hF hU
  refine tc_unique (hF.smul c) hU (c := fun j => c * tc F j U) ht₀ (C := |c| * C) (fun t ht htt => ?_) hj
  have e3 : c * F (fun y => t * U y) - ∑ j ∈ Finset.range 7, t ^ j * (c * tc F j U) =
      c * (F (fun y => t * U y) - ∑ j ∈ Finset.range 7, t ^ j * tc F j U) := by
    rw [mul_sub, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e3, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1 t ht htt) (abs_nonneg c)

/-- Fields at which the function agrees along the ray have equal coefficients. -/
lemma tc_congr (hF : HasT F) {U U' : CLeg d → ℝ} (hU : ∃ R : ℝ, ∀ y, |U y| ≤ R) (hU' : ∃ R : ℝ, ∀ y, |U' y| ≤ R)
    (h : ∀ t : ℝ, F (fun y => t * U' y) = F fun y => t * U y) {j : ℕ} (hj : j ≤ 6) : tc F j U' = tc F j U := by
  obtain ⟨C, t₀, ht₀, h1⟩ := tc_char hF hU
  exact tc_unique hF hU' ht₀ (C := C) (fun t ht htt => by rw [h t]; exact h1 t ht htt) hj

lemma tc_smul_field (hF : HasT F) {U : CLeg d → ℝ} (hU : ∃ R : ℝ, ∀ y, |U y| ≤ R) (s : ℝ) {j : ℕ} (hj : j ≤ 6) :
    tc F j (fun y => s * U y) = s ^ j * tc F j U := by
  have h1 := tc_eq (G := F) hF.choose_spec.choose_spec.choose_spec.2.2 (fun y => one_le_cwt le_rfl y)
    hF.choose_spec.choose_spec.choose_spec.1 hF.choose_spec.choose_spec.choose_spec.2.1 (LinearMap.fst ℝ ℝ ℝ) abs_fst_le hF
    (fun Y => rfl) (scale_bdd hU s) hj
  have h2 := tc_eq (G := F) hF.choose_spec.choose_spec.choose_spec.2.2 (fun y => one_le_cwt le_rfl y)
    hF.choose_spec.choose_spec.choose_spec.1 hF.choose_spec.choose_spec.choose_spec.2.1 (LinearMap.fst ℝ ℝ ℝ) abs_fst_le hF
    (fun Y => rfl) hU hj
  rw [← h1, ← h2, Fam.ev_smul_field (hF.choose_spec.choose_spec.choose_spec.2.2.homog j), map_smul, smul_eq_mul]

/-- Lowest order: the coefficients below vanish, and the lowest one is the leading part. -/
lemma tc_lead (hF : HasT F) {n : ℕ} (hn : n ≤ 6) {G : (CLeg d → ℝ) → ℝ}
    (hG : ∀ t ζ, G (fun x => t * ζ x) = t ^ n * G ζ)
    (ho : UO (fun _ => True) w1 (n + 1) fun (_ : Unit) ζ => F ζ - G ζ) {U : CLeg d → ℝ}
    (hU : ∃ R : ℝ, ∀ y, |U y| ≤ R) : (∀ j < n, tc F j U = 0) ∧ tc F n U = G U := by
  have hT := hF.choose_spec.choose_spec.choose_spec
  have h1 := hT.2.2.lead le_rfl (fun y => one_le_cwt le_rfl y) hT.1 (LinearMap.fst ℝ ℝ ℝ) abs_fst_le hn hG ho hU
  have h2 : ∀ j ≤ 6, tc F j U = (LinearMap.fst ℝ ℝ ℝ) ((hF.choose j).ev U) := fun j hj =>
    (tc_eq hT.2.2 (fun y => one_le_cwt le_rfl y) hT.1 hT.2.1 (LinearMap.fst ℝ ℝ ℝ) abs_fst_le hF (fun Y => rfl) hU hj).symm
  exact ⟨fun j hj => by rw [h2 j (by omega)]; exact h1.1 j hj, by rw [h2 n hn]; exact h1.2⟩

/-- Uniform expansion on bounded fields, and Lipschitz coefficients. -/
lemma tc_uniform (hF : HasT F) {R : ℝ} (hR : 1 ≤ R) : ∃ C t₀ : ℝ, 0 ≤ C ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧
    (∀ U : CLeg d → ℝ, (∀ y, |U y| ≤ R) → ∀ t, 0 < t → t ≤ t₀ →
      |F (fun y => t * U y) - ∑ j ∈ Finset.range 7, t ^ j * tc F j U| ≤ C * t ^ 7) ∧
    (∀ U : CLeg d → ℝ, (∀ y, |U y| ≤ R) → ∀ j ≤ 6, |tc F j U| ≤ C) ∧
    ∀ (U U' : CLeg d → ℝ) (δ : ℝ), 0 ≤ δ → (∀ y, |U y| ≤ R) → (∀ y, |U' y| ≤ R) → (∀ y, |U y - U' y| ≤ δ) →
      ∀ j ≤ 6, |tc F j U - tc F j U'| ≤ C * δ := by
  obtain ⟨P, B, r, hr, hr1, hT⟩ := hF
  have hF : HasT F := ⟨P, B, r, hr, hr1, hT⟩
  have hval : ∀ U : CLeg d → ℝ, (∀ y, |U y| ≤ R) → ∀ j ≤ 6, ((P j).ev U).1 = tc F j U := fun U hU j hj =>
    tc_eq hT (fun y => one_le_cwt le_rfl y) hr hr1 (LinearMap.fst ℝ ℝ ℝ) abs_fst_le hF (fun Y => rfl) ⟨R, hU⟩ hj
  have hB := hT.nonneg
  have hR0 : 0 < R := by linarith
  choose Cl hCl0 hCl using fun j : {j // j ≤ 6} => (P j.1).ev_lipschitz le_rfl (fun y => one_le_cwt le_rfl y)
    (hT.norm j.1 j.2) (fun i _ => (hT.homog j.1 i).le) hR
  have : Fintype {j // j ≤ 6} := Fintype.ofFinite _
  set S := ∑ j, Cl j with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => hCl0 j
  refine ⟨B * R ^ 7 + S, r / R, by positivity, div_pos hr hR0, ?_, fun U hU t ht htt => ?_, fun U hU j hj => ?_,
    fun U U' δ hδ hU hU' hd j hj => ?_⟩
  · rw [div_le_one₀ hR0]; exact hr1.trans hR
  · have h1 := hT.char (fun y => one_le_cwt le_rfl y) hr hr1 (LinearMap.fst ℝ ℝ ℝ) abs_fst_le hR hU t ht
      ((le_div_iff₀ hR0).mp htt)
    have h2 : ∑ j ∈ Finset.range 7, t ^ j * (LinearMap.fst ℝ ℝ ℝ) ((P j).ev U) = ∑ j ∈ Finset.range 7, t ^ j * tc F j U :=
      Finset.sum_congr rfl fun j hj => by
        rw [← hval U hU j (by have := Finset.mem_range.mp hj; omega)]; rfl
    rw [h2] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ht.le _))
  · rw [← hval U hU j hj]
    have h1 := (norm_fst_le _).trans (hT.ev_norm_le le_rfl (fun y => (cwt_pos 0 y).le) hj hR0.le (ζ := U) fun y =>
      (hU y).trans (le_mul_of_one_le_right hR0.le (one_le_cwt le_rfl y)))
    refine h1.trans ?_
    have h2 : B * R ^ j ≤ B * R ^ 7 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by omega)) hB
    linarith
  · rw [← hval U hU j hj, ← hval U' hU' j hj]
    have h1 := (norm_fst_le _).trans (hCl ⟨j, hj⟩ U U' δ hδ hU hU' hd)
    rw [Prod.fst_sub, Real.norm_eq_abs] at h1
    have h2 : Cl ⟨j, hj⟩ ≤ S := Finset.single_le_sum (fun j _ => hCl0 j) (Finset.mem_univ _)
    exact h1.trans (mul_le_mul_of_nonneg_right (h2.trans (by
      have : 0 ≤ B * R ^ 7 := by positivity
      linarith)) hδ)

end Tc

end PCMMassGap
