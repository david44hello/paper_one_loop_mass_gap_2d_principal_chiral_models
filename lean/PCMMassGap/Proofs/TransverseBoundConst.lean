-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.TransverseBoundCell

/-!
# The estimates on one conditional law with one constant

From the moment bound for currents: bounds on conditional means, on the ring part of the remainder,
on the matrices `E_c(u)`, on the noise coefficients, and a crude second moment bound. The constant
depends on the group only. The polynomial loss is `Q ^ 3`, `Q = (1 + β d) (1 + log (2 + R))`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

namespace TBCell

variable {M : PCMGroupRep} (X : TBCell M)

/-- The scale of the polynomial losses. -/
noncomputable def Q : ℝ := (1 + X.β * (M.repDim : ℝ)) * (1 + Real.log (2 + (X.R : ℝ)))

/-- The Frobenius norm. -/
noncomputable def nrm (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : ℝ := Real.sqrt (frobNormSq A)

lemma nrm_nonneg (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : 0 ≤ nrm A := Real.sqrt_nonneg _

lemma nrm_sq (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : nrm A ^ 2 = frobNormSq A :=
  Real.sq_sqrt (frobNormSq_nonneg A)

lemma repDim_one : (1 : ℝ) ≤ M.repDim := by exact_mod_cast M.repDim_pos

lemma log_nonneg' : 0 ≤ Real.log (2 + (X.R : ℝ)) :=
  Real.log_nonneg (by have := X.R_pos; linarith)

lemma Q_facts : 1 ≤ X.Q ∧ X.β ≤ X.Q ∧ X.β * (M.repDim : ℝ) ≤ X.Q ∧
    (1 + X.β * (M.repDim : ℝ)) * Real.log (2 + (X.R : ℝ)) ≤ X.Q := by
  have h1 := X.log_nonneg'
  have h2 := X.hβ
  have h3 := repDim_one (M := M)
  have h4 : 0 ≤ X.β * (M.repDim : ℝ) := by positivity
  have h5 : 0 ≤ (1 + X.β * (M.repDim : ℝ)) * Real.log (2 + (X.R : ℝ)) := by positivity
  have h6 : X.Q = (1 + X.β * (M.repDim : ℝ)) +
      (1 + X.β * (M.repDim : ℝ)) * Real.log (2 + (X.R : ℝ)) := by unfold Q; ring
  have h7 : X.β ≤ X.β * (M.repDim : ℝ) := le_mul_of_one_le_right h2.le h3
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma Hsc_le (C₂ : ℝ) :
    X.β + (C₂ * (1 + X.β * (M.repDim : ℝ)) * Real.log (2 + (X.R : ℝ))) ^ 2 ≤ (1 + C₂ ^ 2) * X.Q ^ 2 := by
  obtain ⟨q1, q2, _, q4⟩ := X.Q_facts
  have h1 := X.log_nonneg'
  have h2 := X.hβ
  have h0 : 0 ≤ (1 + X.β * (M.repDim : ℝ)) * Real.log (2 + (X.R : ℝ)) := by positivity
  have h3 := pow_le_pow_left₀ h0 q4 2
  have h4 : X.β ≤ X.Q ^ 2 := q2.trans (by nlinarith)
  have h5 : (C₂ * (1 + X.β * (M.repDim : ℝ)) * Real.log (2 + (X.R : ℝ))) ^ 2 =
      C₂ ^ 2 * ((1 + X.β * (M.repDim : ℝ)) * Real.log (2 + (X.R : ℝ))) ^ 2 := by ring
  rw [h5]
  nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg C₂)]

lemma Q_pow_le {m n : ℕ} (h : m ≤ n) : X.Q ^ m ≤ X.Q ^ n := pow_le_pow_right₀ X.Q_facts.1 h

lemma Q_pos : 0 < X.Q := lt_of_lt_of_le one_pos X.Q_facts.1

/-- The conditional mean of a current is bounded by the cell average of the test field. -/
theorem abs_j_le (hM : IsSimpleNonAbelianModel M) (hLiu : LiuMomentBound) :
    ∃ Cq : ℝ, 0 < Cq ∧ ∀ (X : TBCell M) {A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}, A ∈ X.lie →
      ∀ {f : Fin 2 → ℝ → ℝ → ℝ} {N O : Fin X.L × Fin X.L → ℝ}, X.CellBd f N O → ∀ ω : X.Ring,
        |X.j A f ω| ≤ Cq * X.Q ^ 3 * nrm A * ((X.L : ℝ)⁻¹ * ∑ c, (N c + O c)) := by
  obtain ⟨C₁, hC₁, h51⟩ := hLiu M hM 1 le_rfl
  refine ⟨4 * C₁, by positivity, fun X A hA f N O hf ω => ?_⟩
  obtain ⟨q1, _, _, q4⟩ := X.Q_facts
  have hL := X.L_pos
  have hA0 := nrm_nonneg A
  unfold j ringFieldCurrent
  rw [abs_mul, abs_of_pos (inv_pos.mpr hL)]
  have hcell : ∀ c : Fin X.L × Fin X.L,
      |pinnedCellExpect M (restrictSubcell X.C ω c)
        (pinnedCellCurrentOfField M (restrictSubcell X.C ω c)
          (fun q => X.edge₁ A (f 0) (subcellShiftSite X.R c q))
          (fun q => X.edge₂ A (f 1) (subcellShiftSite X.R c q)))| ≤
        4 * C₁ * X.Q ^ 3 * nrm A * (N c + O c) := by
    intro c
    have h1 := h51 X.β X.hβ X.R X.hR (restrictSubcell X.C ω c)
      (fun q => X.edge₁ A (f 0) (subcellShiftSite X.R c q))
      (fun q => X.edge₂ A (f 1) (subcellShiftSite X.R c q))
      (fun q => X.isLie (X.smul_mem hA _)) (fun q => X.isLie (X.smul_mem hA _))
    simp only [pow_one, Nat.cast_one, div_one, Real.rpow_one] at h1
    refine (abs_pinnedCellExpect_le M _ _ (continuous_pinnedCellCurrentOfField_ext M _ _ _)).trans
      (h1.trans ?_)
    have h2 := X.stag_le hf A c
    have h3 := staggeredCellC1Norm_nonneg X.R (fun q => X.edge₁ A (f 0) (subcellShiftSite X.R c q))
      (fun q => X.edge₂ A (f 1) (subcellShiftSite X.R c q))
    have hN := hf.N0 c; have hO := hf.O0 c
    have hQ3 : X.Q ≤ X.Q ^ 3 := by simpa using X.Q_pow_le (show 1 ≤ 3 by norm_num)
    have h4 : C₁ * (1 + X.β * (M.repDim : ℝ)) * Real.log (2 + (X.R : ℝ)) ≤ C₁ * X.Q ^ 3 := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (q4.trans hQ3) hC₁.le
    have h5 : Real.sqrt (frobNormSq A) * (2 * N c + 4 * O c) ≤ nrm A * (4 * (N c + O c)) :=
      mul_le_mul_of_nonneg_left (by linarith) hA0
    calc _ ≤ C₁ * X.Q ^ 3 * (nrm A * (4 * (N c + O c))) :=
          mul_le_mul h4 (h2.trans h5) h3 (by have := X.Q_pos; positivity)
      _ = _ := by ring
  calc (X.L : ℝ)⁻¹ * |∑ c, _| ≤ (X.L : ℝ)⁻¹ * ∑ c, 4 * C₁ * X.Q ^ 3 * nrm A * (N c + O c) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun c _ => hcell c)) (inv_nonneg.mpr hL.le)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- The difference between the cell form and its corner value. -/
noncomputable def Rdet {a : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (ha : a ∈ X.lie)
    {φ : ℝ → ℝ → ℝ} (hφ : X.Vanish φ) (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (f : Fin 2 → ℝ → ℝ → ℝ) (ω : X.Ring) : ℝ :=
  jointDerivRDet M X.C X.T (X.dir ha hφ).u (X.anc a (tbCd X.S φ)) (X.anc B f)
    (X.edge₁ B (f 0)) (X.edge₂ B (f 1)) ω

/-- The ring part of the remainder without the endpoint average is bounded by oscillations. -/
theorem abs_Rdet_le (hM : IsSimpleNonAbelianModel M) (hLiu : LiuMomentBound) :
    ∃ Cq : ℝ, 0 < Cq ∧ ∀ (X : TBCell M) {a B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
      (ha : a ∈ X.lie) (_ : B ∈ X.lie) {φ : ℝ → ℝ → ℝ} (hφ : X.Vanish φ)
      {f : Fin 2 → ℝ → ℝ → ℝ} {N O N' O' : Fin X.L × Fin X.L → ℝ},
      X.CellBd (tbCd X.S φ) N O → X.CellBd f N' O' → ∀ ω : X.Ring,
        |X.Rdet ha hφ B f ω| ≤ Cq * X.Q ^ 3 * (nrm a * nrm B) *
          (((X.L : ℝ) ^ 2)⁻¹ * ∑ c, (O c * (N' c + O' c) + N c * O' c)) := by
  obtain ⟨C₂, hC₂, hbd⟩ := abs_jointDerivRDet_le_of_liu_5_1 M hM hLiu
  refine ⟨24 * (1 + C₂ ^ 2), by positivity, fun X a B ha hB φ hφ f N O N' O' hN hf ω => ?_⟩
  have hgr := X.grad_dir ha hφ
  have hL1 := fun (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hA : A ∈ X.lie) g c =>
    X.linComb_anc hA g c
  have hsub : ∀ (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ), A ∈ X.lie → ∀ r s : ℝ,
      IsInLieAlg M (((r : ℝ) : ℂ) • A - ((s : ℝ) : ℂ) • A) := fun A hA r s =>
    X.isLie (X.lie.sub_mem (X.smul_mem hA r) (X.smul_mem hA s))
  have h1 := hbd X.β X.hβ X.R X.L X.hR X.hL X.C X.T X.hskew X.horth X.hexp (X.dir ha hφ).u
    (X.anc a (tbCd X.S φ)) (X.anc B f) (X.edge₁ B (f 0)) (X.edge₂ B (f 1))
    (fun e => by rw [hgr]; exact X.isLie (X.smul_mem ha _))
    (fun e => by rw [hgr]; exact X.isLie (X.smul_mem ha _))
    (fun e => X.isLie (X.smul_mem hB _)) (fun e => X.isLie (X.smul_mem hB _))
    (fun c q => by rw [hgr, hL1 a ha]; exact hsub a ha _ _)
    (fun c q => by rw [hgr, hL1 a ha]; exact hsub a ha _ _)
    (fun c q => by rw [hL1 B hB]; exact hsub B hB _ _)
    (fun c q => by rw [hL1 B hB]; exact hsub B hB _ _) ω
  rw [hgr] at h1
  refine h1.trans ?_
  have hH := X.Hsc_le C₂
  have hna := nrm_nonneg a; have hnB := nrm_nonneg B
  have hLi : 0 ≤ ((X.L : ℝ) ^ 2)⁻¹ := by positivity
  have hQ := X.Q_pos
  have hQ3 : (1 + C₂ ^ 2) * X.Q ^ 2 ≤ (1 + C₂ ^ 2) * X.Q ^ 3 :=
    mul_le_mul_of_nonneg_left (X.Q_pow_le (by norm_num)) (by positivity)
  have hterm : ∀ c : Fin X.L × Fin X.L,
      staggeredCellC1Norm X.R
          (fun q => X.edge₁ a (tbCd X.S φ 0) (subcellShiftSite X.R c q) -
            (linCombPair X.T (X.anc a (tbCd X.S φ) c)).1)
          (fun q => X.edge₂ a (tbCd X.S φ 1) (subcellShiftSite X.R c q) -
            (linCombPair X.T (X.anc a (tbCd X.S φ) c)).2) *
        staggeredCellC1Norm X.R (fun q => X.edge₁ B (f 0) (subcellShiftSite X.R c q))
          (fun q => X.edge₂ B (f 1) (subcellShiftSite X.R c q)) +
      staggeredCellC1Norm X.R (fun _ => (linCombPair X.T (X.anc a (tbCd X.S φ) c)).1)
          (fun _ => (linCombPair X.T (X.anc a (tbCd X.S φ) c)).2) *
        staggeredCellC1Norm X.R
          (fun q => X.edge₁ B (f 0) (subcellShiftSite X.R c q) - (linCombPair X.T (X.anc B f c)).1)
          (fun q => X.edge₂ B (f 1) (subcellShiftSite X.R c q) - (linCombPair X.T (X.anc B f c)).2) ≤
      24 * (nrm a * nrm B) * (O c * (N' c + O' c) + N c * O' c) := by
    intro c
    have e1 := X.stag_sub_le hN ha c
    have e2 := X.stag_le hf B c
    have e3 := X.stag_const_le hN ha c
    have e4 := X.stag_sub_le hf hB c
    have n2 := staggeredCellC1Norm_nonneg X.R (fun q => X.edge₁ B (f 0) (subcellShiftSite X.R c q))
      (fun q => X.edge₂ B (f 1) (subcellShiftSite X.R c q))
    have n4 := staggeredCellC1Norm_nonneg X.R
      (fun q => X.edge₁ B (f 0) (subcellShiftSite X.R c q) - (linCombPair X.T (X.anc B f c)).1)
      (fun q => X.edge₂ B (f 1) (subcellShiftSite X.R c q) - (linCombPair X.T (X.anc B f c)).2)
    have a1 := hN.N0 c; have a2 := hN.O0 c; have a3 := hf.N0 c; have a4 := hf.O0 c
    have m1 := mul_le_mul e1 e2 n2 (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
    have m2 := mul_le_mul e3 e4 n4 (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
    refine (add_le_add m1 m2).trans ?_
    change nrm a * (6 * O c) * (nrm B * (2 * N' c + 4 * O' c)) +
      nrm a * (2 * N c) * (nrm B * (6 * O' c)) ≤ _
    have hab : 0 ≤ nrm a * nrm B := mul_nonneg hna hnB
    have h7 : 0 ≤ nrm a * nrm B * (12 * (O c * N' c) + 12 * (N c * O' c)) := by positivity
    nlinarith [h7]
  have hsum := Finset.sum_le_sum fun c (_ : c ∈ (Finset.univ : Finset (Fin X.L × Fin X.L))) => hterm c
  have hS0 : 0 ≤ ∑ c, (O c * (N' c + O' c) + N c * O' c) := Finset.sum_nonneg fun c _ => by
    have a1 := hN.N0 c; have a2 := hN.O0 c; have a3 := hf.N0 c; have a4 := hf.O0 c
    positivity
  have hH0 : 0 ≤ X.β + (C₂ * (1 + X.β * (M.repDim : ℝ)) * Real.log (2 + (X.R : ℝ))) ^ 2 := by
    have := X.hβ; positivity
  rw [← Finset.mul_sum] at hsum
  calc _ ≤ ((1 + C₂ ^ 2) * X.Q ^ 3) *
        (((X.L : ℝ) ^ 2)⁻¹ * (24 * (nrm a * nrm B) * ∑ c, (O c * (N' c + O' c) + N c * O' c))) := by
        refine mul_le_mul (hH.trans hQ3) (mul_le_mul_of_nonneg_left hsum hLi) ?_ (by positivity)
        refine mul_nonneg hLi (Finset.sum_nonneg fun c _ => add_nonneg ?_ ?_) <;>
          exact mul_nonneg (staggeredCellC1Norm_nonneg _ _ _) (staggeredCellC1Norm_nonneg _ _ _)
    _ = _ := by ring

/-- The matrices `E_c(u)` are bounded by the gradient of the angle on the cell, divided by `L`. -/
theorem Ec_frob_le (hM : IsSimpleNonAbelianModel M) (hLiu : LiuMomentBound) :
    ∃ Cq : ℝ, 0 < Cq ∧ ∀ (X : TBCell M) {a : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
      (ha : a ∈ X.lie) {φ : ℝ → ℝ → ℝ} (hφ : X.Vanish φ) {N O : Fin X.L × Fin X.L → ℝ},
      X.CellBd (tbCd X.S φ) N O → ∀ (ω : X.Ring) c,
        Real.sqrt (realFrobNormSq (X.Ec (X.dir ha hφ) ω c)) ≤
          Cq * X.Q ^ 3 * nrm a * ((X.L : ℝ)⁻¹ * (N c + O c)) := by
  obtain ⟨C₈, C₂, hC₈, hC₂, hbd⟩ := subcellSqrtResidual_frob_le_of_liu_5_1 M hM hLiu
  set d : ℝ := (M.dim : ℝ)
  have hd : 0 < d := by simp only [d]; exact_mod_cast M.dim_pos
  set K : ℝ := 4 + C₈
  refine ⟨4 * ((2 * d) * (48 * K * (1 + K ^ 2) + 8 * (2 * d) * (1 + C₂ ^ 2))), by positivity,
    fun X a ha φ hφ N O hN ω c => ?_⟩
  have h1 := hbd X.β X.h X.hβ X.hh X.R X.L X.hR X.hL X.C X.T X.hskew X.horth X.hexp X.hspan X.hclosed
    X.hsup (X.dir ha hφ).u (X.dir ha hφ).hu (X.dir ha hφ).hbdry ω c
  rw [X.grad_dir ha hφ] at h1
  have hE : X.Ec (X.dir ha hφ) ω c = subcellSqrtDeriv M X.C X.h X.T (X.dir ha hφ).u (X.dir ha hφ).hu ω c -
      (adMatrix M X.T ((X.dir ha hφ).u (subcellShiftSite X.R c (0, 0))) *
          subcellSqrtMat M X.C X.h X.T ω c -
        subcellSqrtMat M X.C X.h X.T ω c *
          adMatrix M X.T ((X.dir ha hφ).u (subcellShiftSite X.R c (0, 0)))) := rfl
  rw [hE]
  refine h1.trans ?_
  obtain ⟨q1, q2, q3, q4⟩ := X.Q_facts
  have hQ := X.Q_pos
  have hH := X.Hsc_le C₂
  have hlog := X.log_nonneg'
  have hβ := X.hβ
  have hrd := repDim_one (M := M)
  have hsq : X.β * Real.sqrt (M.repDim : ℝ) ≤ X.β * (M.repDim : ℝ) := by
    refine mul_le_mul_of_nonneg_left ?_ hβ.le
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  set Ms : ℝ := 4 * X.β * Real.sqrt (M.repDim : ℝ) +
    C₈ * (1 + X.β * (M.repDim : ℝ)) * Real.log (2 + (X.R : ℝ)) with hMs
  have hMs0 : 0 ≤ Ms := by positivity
  have hMsK : Ms ≤ K * X.Q := by
    have e1 : C₈ * (1 + X.β * (M.repDim : ℝ)) * Real.log (2 + (X.R : ℝ)) ≤ C₈ * X.Q := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left q4 hC₈.le
    have e2 : 4 * X.β * Real.sqrt (M.repDim : ℝ) ≤ 4 * X.Q := by nlinarith
    simp only [hMs, K]; nlinarith
  have hMs2 : 1 + Ms ^ 2 ≤ (1 + K ^ 2) * X.Q ^ 2 := by
    have e1 := pow_le_pow_left₀ hMs0 hMsK 2
    have e2 : 1 ≤ X.Q ^ 2 := one_le_pow₀ q1
    nlinarith
  have hK0 : 0 < K := by positivity
  have hprod : Ms * (1 + Ms ^ 2) ≤ K * (1 + K ^ 2) * X.Q ^ 3 := by
    have := mul_le_mul hMsK hMs2 (by positivity) (by positivity)
    calc _ ≤ _ := this
      _ = _ := by ring
  have hQ23 : X.Q ^ 2 ≤ X.Q ^ 3 := X.Q_pow_le (by norm_num)
  have hEsc : (2 * d) * (48 * Ms * (1 + Ms ^ 2) + 8 * (2 * d) *
      (X.β + (C₂ * (1 + X.β * (M.repDim : ℝ)) * Real.log (2 + (X.R : ℝ))) ^ 2)) ≤
      (2 * d) * (48 * K * (1 + K ^ 2) + 8 * (2 * d) * (1 + C₂ ^ 2)) * X.Q ^ 3 := by
    rw [mul_assoc (2 * d) _ (X.Q ^ 3)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have e1 : X.β + (C₂ * (1 + X.β * (M.repDim : ℝ)) * Real.log (2 + (X.R : ℝ))) ^ 2 ≤
        (1 + C₂ ^ 2) * X.Q ^ 3 := hH.trans (mul_le_mul_of_nonneg_left hQ23 (by positivity))
    have e2 := mul_le_mul_of_nonneg_left e1 (by positivity : 0 ≤ 8 * (2 * d))
    nlinarith
  have hst := X.stag_le hN a c
  have hN0 := hN.N0 c; have hO0 := hN.O0 c
  have hLi : 0 ≤ (X.L : ℝ)⁻¹ := inv_nonneg.mpr X.L_pos.le
  have hst' : (X.L : ℝ)⁻¹ * staggeredCellC1Norm X.R
      (fun q => X.edge₁ a (tbCd X.S φ 0) (subcellShiftSite X.R c q))
      (fun q => X.edge₂ a (tbCd X.S φ 1) (subcellShiftSite X.R c q)) ≤
      (X.L : ℝ)⁻¹ * (nrm a * (4 * (N c + O c))) :=
    mul_le_mul_of_nonneg_left (hst.trans (mul_le_mul_of_nonneg_left (by linarith) (nrm_nonneg a))) hLi
  calc _ ≤ ((2 * d) * (48 * K * (1 + K ^ 2) + 8 * (2 * d) * (1 + C₂ ^ 2)) * X.Q ^ 3) *
        ((X.L : ℝ)⁻¹ * (nrm a * (4 * (N c + O c)))) :=
        mul_le_mul hEsc hst' (mul_nonneg hLi (staggeredCellC1Norm_nonneg _ _ _)) (by positivity)
    _ = _ := by ring

/-- The scalar product of the corner coordinates of two test fields. -/
lemma dot_anc {A B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hA : A ∈ X.lie) (hB : B ∈ X.lie)
    (f g : Fin 2 → ℝ → ℝ → ℝ) (c : Fin X.L × Fin X.L) :
    dotProduct ((X.anc A f c) ∘ finProdFinEquiv.symm) ((X.anc B g c) ∘ finProdFinEquiv.symm) =
      frobInner A B * ∑ μ : Fin 2, f μ ((c.1.1 : ℝ) / (X.L : ℝ)) ((c.2.1 : ℝ) / (X.L : ℝ)) *
        g μ ((c.1.1 : ℝ) / (X.L : ℝ)) ((c.2.1 : ℝ) / (X.L : ℝ)) := by
  simp only [dotProduct, Function.comp_apply, anc]
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← frobInner_eq_sum_coords_of_mem_span M X.T X.hskew X.horth hA hB, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- The noise coefficients of a current are bounded by the corner values. -/
theorem sqrt_anc_le (hM : IsSimpleNonAbelianModel M) (hLiu : LiuMomentBound) :
    ∃ Cq : ℝ, 0 < Cq ∧ ∀ (X : TBCell M) {B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}, B ∈ X.lie →
      ∀ {f : Fin 2 → ℝ → ℝ → ℝ} {N O : Fin X.L × Fin X.L → ℝ}, X.CellBd f N O → ∀ (ω : X.Ring) c,
        dotProduct ((subcellSqrtMat M X.C X.h X.T ω c).mulVec ((X.anc B f c) ∘ finProdFinEquiv.symm))
            ((subcellSqrtMat M X.C X.h X.T ω c).mulVec ((X.anc B f c) ∘ finProdFinEquiv.symm)) ≤
          Cq * (X.h + 1) * X.Q ^ 3 * (nrm B * N c) ^ 2 := by
  obtain ⟨C₂, hC₂, hbd⟩ := abs_pinnedCellFieldHessianBilin_le_of_liu_5_1 M hM hLiu
  refine ⟨2 + 4 * (1 + C₂ ^ 2), by positivity, fun X B hB f N O hf ω c => ?_⟩
  set w : Fin (2 * M.dim) → ℝ := (X.anc B f c) ∘ finProdFinEquiv.symm with hw
  set Cc := subcellSqrtMat M X.C X.h X.T ω c
  set Hc := cellHessianMat M (restrictSubcell X.C ω c) X.T
  have hspec := subcellSqrtMat_spec M X.hM X.hβ X.hh X.hR X.C X.T X.hskew X.horth X.hexp X.hsup c
  have hsym : ∀ i j, Cc i j = Cc j i := fun i j => by
    have h1 := congrFun (congrFun (hspec.1 ω).eq j) i
    simpa [Cc, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  have hCsq : Cc * Cc = (X.h + 1) • (1 : Matrix (Fin (2 * M.dim)) (Fin (2 * M.dim)) ℝ) - Hc :=
    hspec.2.1 ω
  have hquad : dotProduct (Cc.mulVec w) (Cc.mulVec w) =
      (X.h + 1) * dotProduct w w - dotProduct w (Hc.mulVec w) := by
    have h1 : dotProduct (Cc.mulVec w) (Cc.mulVec w) = dotProduct w ((Cc * Cc).mulVec w) := by
      rw [← Matrix.mulVec_mulVec]
      simp only [dotProduct, Matrix.mulVec]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym i j]; ring
    rw [h1, hCsq, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
  have hN := hf.N0 c
  have hnB := nrm_nonneg B
  have hww : dotProduct w w ≤ 2 * (nrm B * N c) ^ 2 := by
    rw [hw, X.dot_anc hB hB]
    have e0 := sq_le_sq.mpr ((hf.corner c 0).trans (le_abs_self (N c)))
    have e1 := sq_le_sq.mpr ((hf.corner c 1).trans (le_abs_self (N c)))
    rw [Fin.sum_univ_two, mul_pow, nrm_sq]
    have hB0 := frobNormSq_nonneg B
    change frobNormSq B * _ ≤ _
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add e0 e1) hB0]
  have hHw : |dotProduct w (Hc.mulVec w)| ≤ (1 + C₂ ^ 2) * X.Q ^ 2 * (nrm B * (2 * N c)) ^ 2 := by
    rw [hw, cellHessianMat_quad_eq_pinnedCellHessianBilin, ← pinnedCellFieldHessianBilin_const]
    have hl := linCombPair_isInLieAlg M X.T X.hskew X.horth X.hexp (X.anc B f c)
    refine (hbd X.β X.hβ X.R X.hR (restrictSubcell X.C ω c) _ _ _ _ (fun _ => hl.1) (fun _ => hl.2)
      (fun _ => hl.1) (fun _ => hl.2)).trans ?_
    have hst := X.stag_const_le hf hB c
    have hst0 := staggeredCellC1Norm_nonneg X.R (fun _ : LatticeSite => (linCombPair X.T (X.anc B f c)).1)
      (fun _ => (linCombPair X.T (X.anc B f c)).2)
    rw [mul_assoc, ← sq]
    refine mul_le_mul (X.Hsc_le C₂) (pow_le_pow_left₀ hst0 hst 2) (sq_nonneg _) (by have := X.Q_pos; positivity)
  have hneg : -dotProduct w (Hc.mulVec w) ≤ (1 + C₂ ^ 2) * X.Q ^ 2 * (nrm B * (2 * N c)) ^ 2 :=
    (neg_le_abs _).trans hHw
  have hh := X.hh
  have hQ3 : 1 ≤ X.Q ^ 3 := one_le_pow₀ X.Q_facts.1
  have hQ23 : X.Q ^ 2 ≤ X.Q ^ 3 := X.Q_pow_le (by norm_num)
  set Y : ℝ := (nrm B * N c) ^ 2 with hY
  have hY0 : 0 ≤ Y := sq_nonneg _
  have e1 : (nrm B * (2 * N c)) ^ 2 = 4 * Y := by rw [hY]; ring
  rw [e1] at hneg
  rw [hquad]
  have h1 : (X.h + 1) * dotProduct w w ≤ (X.h + 1) * (2 * Y) :=
    mul_le_mul_of_nonneg_left hww (by linarith)
  have h2 : (X.h + 1) * (2 * Y) ≤ (X.h + 1) * (2 * Y) * X.Q ^ 3 :=
    le_mul_of_one_le_right (by positivity) hQ3
  have h3 : (1 + C₂ ^ 2) * X.Q ^ 2 * (4 * Y) ≤ (X.h + 1) * ((1 + C₂ ^ 2) * X.Q ^ 3 * (4 * Y)) := by
    have e2 : (1 + C₂ ^ 2) * X.Q ^ 2 * (4 * Y) ≤ (1 + C₂ ^ 2) * X.Q ^ 3 * (4 * Y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ23 (by positivity)) (by positivity)
    exact e2.trans (le_mul_of_one_le_left (by have := X.Q_pos; positivity) (by linarith))
  calc _ ≤ (X.h + 1) * (2 * Y) * X.Q ^ 3 + (X.h + 1) * ((1 + C₂ ^ 2) * X.Q ^ 3 * (4 * Y)) := by linarith
    _ = _ := by ring

/-- A crude second moment bound for a bounded test field, with a power of the side `S`. -/
theorem integral_J_sq_crude {A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hA : A ∈ X.lie)
    {f : Fin 2 → ℝ → ℝ → ℝ} {V : ℝ} (hV : ∀ μ x y, |f μ x y| ≤ V) :
    ∫ p, X.J A f p ^ 2 ∂X.mu ≤ 320 * (X.h + 1) * X.Q ^ 2 * (X.S : ℝ) ^ 2 * (nrm A * V) ^ 2 := by
  have hV0 : 0 ≤ V := (abs_nonneg _).trans (hV 0 0 0)
  have hnA := nrm_nonneg A
  have hsc : ∀ r : ℝ, |r| ≤ V → Real.sqrt (frobNormSq (((r : ℝ) : ℂ) • A)) ≤ 2 * (nrm A * V) := by
    intro r hr
    have hsq : frobNormSq (((r : ℝ) : ℂ) • A) = r ^ 2 * frobNormSq A := by
      unfold frobNormSq frobInner
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal,
        ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]; ring
    rw [hsq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]
    change |r| * nrm A ≤ _
    nlinarith [mul_le_mul_of_nonneg_right hr hnA, mul_nonneg hnA hV0]
  have hanc : ∀ c, ∑ i : Fin 2 × Fin M.dim, (X.anc A f c i) ^ 2 ≤ (2 * (nrm A * V)) ^ 2 := by
    intro c
    have h1 := X.dot_anc hA hA f f c
    have h2 : ∑ i : Fin 2 × Fin M.dim, (X.anc A f c i) ^ 2 =
        dotProduct ((X.anc A f c) ∘ finProdFinEquiv.symm) ((X.anc A f c) ∘ finProdFinEquiv.symm) := by
      simp only [dotProduct, Function.comp_apply]
      rw [← Equiv.sum_comp finProdFinEquiv]
      simp only [Equiv.symm_apply_apply, sq]
    rw [h2, h1, Fin.sum_univ_two, mul_pow, mul_pow, nrm_sq]
    have e := fun μ => sq_le_sq.mpr ((hV μ ((c.1.1 : ℝ) / (X.L : ℝ)) ((c.2.1 : ℝ) / (X.L : ℝ))).trans
      (le_abs_self V))
    have hA0 := frobNormSq_nonneg A
    change frobNormSq A * _ ≤ _
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add (e 0) (e 1)) hA0, mul_nonneg hA0 (sq_nonneg V)]
  have h := crude_jointCurrent_L2_le M X.hM X.hβ X.hh X.hR X.hL X.C X.T X.hskew X.horth X.hexp X.hsup
    (X.edge₁ A (f 0)) (X.edge₂ A (f 1)) (X.anc A f) (A := 2 * (nrm A * V)) (by positivity)
    (fun p => hsc _ (hV 0 _ _)) (fun p => hsc _ (hV 1 _ _)) hanc
  refine h.trans ?_
  obtain ⟨q1, q2, q3, _⟩ := X.Q_facts
  have hβ := X.hβ
  have hh := X.hh
  have hrd := repDim_one (M := M)
  have hSS : ((X.R * X.L : ℕ) : ℝ) = (X.S : ℝ) := rfl
  have hS1 : (1 : ℝ) ≤ X.S := by exact_mod_cast X.S_pos
  have hRS : (X.R : ℝ) ≤ X.S := by
    rw [X.S_cast]; exact le_mul_of_one_le_right X.R_pos.le (by exact_mod_cast X.hL)
  have hβd : X.β ^ 2 * (M.repDim : ℝ) ≤ X.Q ^ 2 := by
    have e1 : X.β ^ 2 * (M.repDim : ℝ) = X.β * (X.β * (M.repDim : ℝ)) := by ring
    rw [e1, sq]; exact mul_le_mul q2 q3 (by positivity) X.Q_pos.le
  have hQS : 1 ≤ X.Q ^ 2 * (X.S : ℝ) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ q1) (one_le_pow₀ hS1)
  have h1 : (8 * X.β * ((X.R * X.L : ℕ) : ℝ) * Real.sqrt (M.repDim : ℝ)) ^ 2 ≤
      64 * (X.Q ^ 2 * (X.S : ℝ) ^ 2) := by
    rw [hSS, mul_pow, Real.sq_sqrt (by linarith)]
    have e1 : (8 * X.β * (X.S : ℝ)) ^ 2 * (M.repDim : ℝ) =
        64 * ((X.β ^ 2 * (M.repDim : ℝ)) * (X.S : ℝ) ^ 2) := by ring
    rw [e1]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hβd (sq_nonneg _)) (by norm_num)
  have h2 : 8 * (X.R : ℝ) ^ 2 * X.β ^ 2 * (M.repDim : ℝ) ≤ 8 * (X.Q ^ 2 * (X.S : ℝ) ^ 2) := by
    have e1 : 8 * (X.R : ℝ) ^ 2 * X.β ^ 2 * (M.repDim : ℝ) =
        8 * ((X.β ^ 2 * (M.repDim : ℝ)) * (X.R : ℝ) ^ 2) := by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hβd (pow_le_pow_left₀ X.R_pos.le hRS 2)
      (sq_nonneg _) (sq_nonneg _)) (by norm_num)
  have h3 : X.β ≤ X.Q ^ 2 * (X.S : ℝ) ^ 2 := by
    have e1 : X.Q ≤ X.Q ^ 2 := by nlinarith
    exact (q2.trans e1).trans (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hS1))
  set W : ℝ := X.Q ^ 2 * (X.S : ℝ) ^ 2 with hW
  have h4 : (8 * X.β * ((X.R * X.L : ℕ) : ℝ) * Real.sqrt (M.repDim : ℝ)) ^ 2 +
      (X.h + 1 + X.β + 8 * (X.R : ℝ) ^ 2 * X.β ^ 2 * (M.repDim : ℝ)) ≤ 80 * (X.h + 1) * W := by
    nlinarith [mul_nonneg hh (by linarith : (0 : ℝ) ≤ W)]
  calc _ ≤ 80 * (X.h + 1) * W * (2 * (nrm A * V)) ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
    _ = _ := by rw [hW]; ring

end TBCell

end PCMMassGap
