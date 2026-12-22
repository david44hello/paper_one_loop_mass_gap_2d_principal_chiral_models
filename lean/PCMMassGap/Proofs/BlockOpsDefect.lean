-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.BlockOpsDiv
public import PCMMassGap.Proofs.BlockOpsPos
public import PCMMassGap.Proofs.BlockOpsAlg

/-!
# Block operators, step 4: the defect (`[SharpO4, pp. 37, 38]`)

`c β T b' d' = c d P = 0` and `(β' - T* β T - d' d'*) b' d' = 0`. So both factor through the curl. The constant `λ` is chosen from the size of the
two factors, before the block size.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Filter

namespace BKer

variable {prof : SmoothL5Profile1D} {K π z η : ℕ → ℕ → BKer} {b β τ : ℕ → ℕ → Matrix (Fin 2) (Fin 2) BKer} {w : ℕ → ℕ → Fin 2 → BKer}

lemma of_unit_ne (k : Fin 2) : unitAxisStep k ≠ 0 := by
  fin_cases k <;> simp [unitAxisStep]

lemma of_eq_zero_of_mul_dd {f : BKer} (k : Fin 2) (h : f * dd k = 0) : f = 0 := eq_zero_of_mul_sh_sub_one (of_unit_ne k) h

lemma of_star_eq_zero {f : BKer} (h : star f = 0) : f = 0 := by rw [← star_star f, h, star_zero]

lemma of_eq_zero_of_mul_star_dd {f : BKer} (k : Fin 2) (h : f * star (dd k) = 0) : f = 0 :=
  of_star_eq_zero (of_eq_zero_of_mul_dd k (by rw [← star_star (dd k), ← star_mul', h, star_zero]))

/-- `c β T = z c' β'` with `z` of size `L ^ (-2)`. -/
theorem exists_curl_factor (hb : LiftData K b β w) (hτ : InterData prof π b τ) :
    ∃ z, US 0 2 z ∧ ∀ᶠ L in atTop, ∀ h, Cm * (β L h * τ L h) = z L h • (Cm * β L (h + 1)).map (up L) := by
  have h1 : ∀ i j, US 2 1 fun L h => (β L h * τ L h) i j := fun i j => by
    simp only [Matrix.mul_apply]
    exact US.sum _ fun k => (hτ.τ_us k j).mul_left (hb.β_ub i k)
  have h2 : ∀ j, US 0 2 fun L h => (Cm * (β L h * τ L h)) 0 j := fun j => by
    have h3 := (((h1 0 j).dd_mul 1).neg.add ((h1 1 j).dd_mul 0)).weaken (Nat.zero_le _) le_rfl
    refine h3.congr (Eventually.of_forall fun L n => ?_)
    rw [Matrix.mul_apply (M := Cm), Fin.sum_univ_two]
    simp [Cm]
  have h4 : ∀ j, US 0 2 fun L h => (Cm * (β L h * τ L h) * (b L (h + 1)).map (up L)) 0 j := fun j => by
    simp only [Matrix.mul_apply (M := Cm * (β _ _ * τ _ _)), Matrix.map_apply]
    exact US.sum _ fun k => (h2 k).mul_up (hb.b_ub k j).succ
  obtain ⟨z, hz, h5⟩ := exists_syzygy_up (h4 0) (h4 1) (by
    filter_upwards [hb.β_mul, hτ.τ_d] with L h6 h7 h
    have h8 : Cm * (β L h * τ L h) * (b L (h + 1)).map (up L) * Dm.map (up L) = 0 := by
      rw [Matrix.mul_assoc, ← map_up_mul, Matrix.mul_assoc, Matrix.mul_assoc, h7, Matrix.mul_smul, ← Matrix.mul_assoc (β L h), h6,
        Matrix.one_mul, Matrix.mul_smul, Cm_mul_Dm, smul_zero]
    have h9 := congrFun (congrFun h8 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h9
    exact h9)
  refine ⟨z, hz, ?_⟩
  filter_upwards [h5, hb.b_mul] with L h6 h7 h
  have h8 : Cm * (β L h * τ L h) * (b L (h + 1)).map (up L) = z L h • Cm.map (up L) := by
    ext1 i j
    rw [Fin.fin_one_eq_zero i]
    fin_cases j
    · exact (h6 h).1.trans (by simp [Cm])
    · exact (h6 h).2.trans (by simp [Cm])
  calc Cm * (β L h * τ L h) = Cm * (β L h * τ L h) * (b L (h + 1)).map (up L) * (β L (h + 1)).map (up L) := by
        rw [Matrix.mul_assoc _ ((b L (h + 1)).map (up L)), ← map_up_mul, h7, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
    _ = _ := by rw [h8, Matrix.smul_mul, map_up_mul]

/-- A symmetric coarse matrix that annihilates the gradient is `c* η c`. -/
theorem exists_curl_curl {V : ℕ → ℕ → Matrix (Fin 2) (Fin 2) BKer} (hV : ∀ i j, UB fun L h => V L h i j)
    (hs : ∀ᶠ L in atTop, ∀ h, (V L h)ᴴ = V L h) (hd : ∀ᶠ L in atTop, ∀ h, V L h * Dm = 0) :
    ∃ η, UB η ∧ ∀ᶠ L in atTop, ∀ h, star (η L h) = η L h ∧ V L h = η L h • (Cmᴴ * Cm) := by
  have h1 : ∀ i, ∃ ξ, UB ξ ∧ ∀ᶠ L in atTop, ∀ h, V L h i 0 = -(ξ L h * dd 1) ∧ V L h i 1 = ξ L h * dd 0 := fun i =>
    exists_syzygy (hV i 0) (hV i 1) (by
      filter_upwards [hd] with L h2 h
      have h3 := congrFun (congrFun (h2 h) i) 0
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h3
      exact h3)
  obtain ⟨x0, hx0, h2⟩ := h1 0
  obtain ⟨x1, hx1, h3⟩ := h1 1
  obtain ⟨y, hy, h4⟩ := exists_syzygy hx0.star hx1.star (by
    filter_upwards [hs, hd, h2, h3] with L h4 h5 h6 h7 h
    have e1 : star (V L h 1 0) = V L h 0 1 := congrFun (congrFun (h4 h) 0) 1
    have e2 : star (V L h 1 1) = V L h 1 1 := congrFun (congrFun (h4 h) 1) 1
    have e3 := congrFun (congrFun (h5 h) 1) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two] at e3
    replace e3 : V L h 1 0 * dd 0 + V L h 1 1 * dd 1 = 0 := e3
    have e4 := congrArg star e3
    simp only [star_add, star_mul', star_zero, e1, e2] at e4
    rw [(h6 h).2, (h7 h).2] at e4
    have e5 : x0 L h * star (dd 0) + x1 L h * star (dd 1) = 0 := of_eq_zero_of_mul_dd 0 (by linear_combination e4)
    have e6 := congrArg star e5
    simpa only [star_add, star_mul', star_zero, star_star] using e6)
  refine ⟨_, hy.star, ?_⟩
  filter_upwards [hs, h2, h3, h4] with L h5 h6 h7 h8 h
  have a0 : x0 L h = -(star (y L h) * star (dd 1)) := by rw [← star_star (x0 L h), (h8 h).1, star_neg, star_mul']
  have a1 : x1 L h = star (y L h) * star (dd 0) := by rw [← star_star (x1 L h), (h8 h).2, star_mul']
  constructor
  · have e2 : star (V L h 1 1) = V L h 1 1 := congrFun (congrFun (h5 h) 1) 1
    rw [(h7 h).2, a1] at e2
    simp only [star_mul', star_star] at e2 ⊢
    refine sub_eq_zero.1 (of_eq_zero_of_mul_dd 0 (of_eq_zero_of_mul_star_dd 0 ?_))
    linear_combination e2
  · have b1 := h6 h
    have b2 := h7 h
    rw [a0] at b1
    rw [a1] at b2
    ext1 i j
    rw [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_one]
    fin_cases i <;> fin_cases j
    · exact b1.1.trans (by simp [Cm]; ring)
    · exact b1.2.trans (by simp [Cm]; ring)
    · exact b2.1.trans (by simp [Cm]; ring)
    · exact b2.2.trans (by simp [Cm]; ring)

/-- `T* d = d' Q`, the adjoint form. -/
lemma of_star_τ_d {L : ℕ} {q : BKer} {τ : Matrix (Fin 2) (Fin 2) BKer} (hτ : Dmᴴ * τ = star q • (Dmᴴ).map (up L)) :
    τᴴ * Dm = q • Dm.map (up L) := by
  have h2 := congrArg Matrix.conjTranspose hτ
  rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul, star_star, map_up_conjTranspose,
    Matrix.conjTranspose_conjTranspose] at h2

/-- The defect annihilates the current `b' d'`. -/
lemma of_defect_mul {L : ℕ} {q K' π : BKer} {b β b' β' τ : Matrix (Fin 2) (Fin 2) BKer} (hβ : β * b = 1) (hβ' : β' * b' = 1)
    (hK' : Dmᴴ * (b' * Dm) = K' • (1 : Matrix (Fin 1) (Fin 1) BKer)) (hq : 1 - dn L (q * π) = K')
    (hτ : Dmᴴ * τ = star q • (Dmᴴ).map (up L)) (hτd : τ * (b' * Dm).map (up L) = π • (b * Dm)) :
    (β' - (τᴴ * (β * τ)).map (dn L) - Dm * Dmᴴ) * (b' * Dm) = 0 := by
  have h1 : (τᴴ * (β * τ)).map (dn L) * (b' * Dm) = dn L (q * π) • Dm := by
    rw [← dn_map_mul_up, Matrix.mul_assoc, Matrix.mul_assoc, hτd, Matrix.mul_smul, ← Matrix.mul_assoc β, hβ, Matrix.one_mul,
      Matrix.mul_smul, of_star_τ_d hτ, smul_smul, dn_smul_up, mul_comm π]
  have h2 : Dm * (K' • (1 : Matrix (Fin 1) (Fin 1) BKer)) = K' • Dm := by rw [Matrix.mul_smul, Matrix.mul_one]
  rw [Matrix.sub_mul, Matrix.sub_mul, h1, ← Matrix.mul_assoc β', hβ', Matrix.one_mul, Matrix.mul_assoc Dm, hK', h2, ← hq, sub_smul, one_smul]
  abel

/-- **The defect.** -/
theorem exists_defect (hK : PrecData prof K π) (hb : LiftData K b β w) (hτ : InterData prof π b τ) :
    ∃ z η, DefectData β τ z η := by
  obtain ⟨z, hz, h1⟩ := exists_curl_factor hb hτ
  set E : ℕ → ℕ → Matrix (Fin 2) (Fin 2) BKer := fun L h =>
    β L (h + 1) - ((τ L h)ᴴ * (β L h * τ L h)).map (dn L) - Dm * Dmᴴ with hE
  have hN : ∀ i j, UB fun L h => (((τ L h)ᴴ * (β L h * τ L h)).map (dn L)) i j := fun i j => by
    have h2 : ∀ i j, US 2 1 fun L h => (β L h * τ L h) i j := fun i j => by
      simp only [Matrix.mul_apply]
      exact US.sum _ fun k => (hτ.τ_us k j).mul_left (hb.β_ub i k)
    simp only [Matrix.map_apply, Matrix.mul_apply (M := (τ _ _)ᴴ), map_sum, Matrix.conjTranspose_apply]
    exact UB.sum _ fun k => (hτ.τ_us k i).dn_star_mul (h2 k j) rfl
  have hEu : ∀ i j, UB fun L h => E L h i j := fun i j => by
    have h2 : UB fun _ _ => (Dm * Dmᴴ) i j := by
      have h3 : (Dm * Dmᴴ) i j = dd i * star (dd j) := by simp [Matrix.mul_apply, Dm]
      rw [h3]; exact (UB.dd i).mul (UB.dd j).star
    exact ((hb.β_ub i j).succ.sub (hN i j)).sub h2
  have hEs : ∀ᶠ L in atTop, ∀ h, (E L h)ᴴ = E L h := by
    filter_upwards [hb.β_herm] with L h2 h
    have h3 : (((τ L h)ᴴ * (β L h * τ L h)).map (dn L))ᴴ = ((τ L h)ᴴ * (β L h * τ L h)).map (dn L) := by
      have h4 : ((τ L h)ᴴ * (β L h * τ L h))ᴴ = (τ L h)ᴴ * (β L h * τ L h) := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, h2, Matrix.mul_assoc]
      conv_rhs => rw [← h4]
      ext1 i j
      simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_dn]
    simp only [hE]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, h2, h3, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hmul : ∀ {F G : ℕ → ℕ → Matrix (Fin 2) (Fin 2) BKer}, (∀ i j, UB fun L h => F L h i j) → (∀ i j, UB fun L h => G L h i j) →
      ∀ i j, UB fun L h => (F L h * G L h) i j := fun hF hG i j => by
    simp only [Matrix.mul_apply]
    exact UB.sum _ fun k => (hF i k).mul (hG k j)
  obtain ⟨η, hη, h5⟩ := exists_curl_curl (V := fun L h => b L (h + 1) * (E L h * b L (h + 1)))
    (hmul (fun i j => (hb.b_ub i j).succ) (hmul hEu fun i j => (hb.b_ub i j).succ))
    (by
      filter_upwards [hEs, hb.b_herm] with L h2 h3 h
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, h2, h3, Matrix.mul_assoc])
    (by
      filter_upwards [hb.β_mul, hb.div, hK.Q_pi, hτ.d_τ, hτ.τ_d] with L h2 h3 h4 h6 h7 h
      rw [Matrix.mul_assoc, Matrix.mul_assoc, of_defect_mul (h2 h) (h2 (h + 1)) (h3 (h + 1)) (h4 h) (h6 h) (h7 h), Matrix.mul_zero])
  refine ⟨z, η, hz, hη, h5.mono fun L h2 h => (h2 h).1, h1, ?_⟩
  filter_upwards [h5, hb.β_mul, hb.b_mul] with L h2 h3 h4 h
  change E L h = _
  calc E L h = β L (h + 1) * (b L (h + 1) * (E L h * b L (h + 1))) * β L (h + 1) := by
        rw [← Matrix.mul_assoc, h3, Matrix.one_mul, Matrix.mul_assoc, h4, Matrix.mul_one]
    _ = _ := by rw [(h2 h).2, Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]

lemma of_lamAt_ub (lam : ℝ) : UB fun _ h => lamAt lam h := by
  refine ((UB.cst lam).zeroCase ⟨1, one_pos, _, Bd.cst 1 0⟩).congr (Eventually.of_forall fun L h => ?_)
  rw [lamAt]; split_ifs <;> rfl

/-- **The choice of the constant**, and the root of `η + λ - λ_h z* z`. -/
theorem exists_lam (hd : DefectData β τ z η) : ∃ lam : ℝ, 0 ≤ lam ∧ ∃ s, UB s ∧ ∀ᶠ L in atTop, ∀ h, star (s L h) = s L h ∧
    s L h * s L h = η L h + cst lam - lamAt lam h * dn L (star (z L h) * z L h) := by
  obtain ⟨a, ha, C, hC⟩ := hd.η_ub
  obtain ⟨A, hA⟩ := hd.z_us.dn_star_mul_small
  have hlim : ∀ᶠ L : ℕ in atTop, A * (1 / (L : ℝ)) ^ 2 ≤ 1 / 2 := by
    have h1 : Tendsto (fun L : ℕ => A * (1 / (L : ℝ)) ^ 2) atTop (nhds (A * 0 ^ 2)) :=
      (tendsto_one_div_atTop_nhds_zero_nat.pow 2).const_mul A
    exact h1.eventually_le_const (by norm_num)
  set lam : ℝ := 2 * (|C| + 1) with hlam
  have hl0 : 0 ≤ lam := by positivity
  have hz1 : US 0 1 z := hd.z_us.weaken le_rfl (by norm_num)
  have hF : UB fun L h => η L h + cst lam - lamAt lam h * dn L (star (z L h) * z L h) :=
    (hd.η_ub.add (UB.cst lam)).sub ((of_lamAt_ub lam).mul (hz1.dn_star_mul hz1 rfl))
  have hP : UPos fun L h => η L h + cst lam - lamAt lam h * dn L (star (z L h) * z L h) := by
    constructor
    · filter_upwards [hd.η_star] with L h1 h
      simp only [star_sub, star_add, star_mul', star_cst, star_dn, star_star, h1, lamAt, mul_comm]
    · refine ⟨1, one_pos, ?_⟩
      filter_upwards [hC, hA, hlim] with L h1 h2 h3 h p
      have e1 : ‖sym (η L h) p‖ ≤ |C| := (norm_sym_le ((h1.1 h).mono ha.le le_rfl) p).trans (le_abs_self C)
      have e2 : ‖sym (dn L (star (z L h) * z L h)) p‖ ≤ 1 / 2 := (norm_sym_le (h2 h) p).trans h3
      have e3 : ‖sym (lamAt lam h * dn L (star (z L h) * z L h)) p‖ ≤ lam * (1 / 2) := by
        rw [sym_mul, norm_mul, lamAt, sym_cst, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul ?_ e2 (norm_nonneg _) hl0
        split_ifs
        · simpa using hl0
        · exact (abs_of_nonneg hl0).le
      have e4 := (abs_le.1 ((Complex.abs_re_le_norm _).trans e1)).1
      have e5 := (abs_le.1 ((Complex.abs_re_le_norm _).trans e3)).2
      rw [sym_sub, sym_add, sym_cst, Complex.sub_re, Complex.add_re, Complex.ofReal_re]
      linarith
  obtain ⟨S, hS, -, h4⟩ := exists_root_ub hF hP
  exact ⟨lam, hl0, S, hS, h4.mono fun L h5 h => ⟨(h5 h).2, (h5 h).1⟩⟩

end BKer

end PCMMassGap
