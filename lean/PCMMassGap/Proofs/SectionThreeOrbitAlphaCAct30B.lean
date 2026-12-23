-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitAlphaCObs30B
import Mathlib

/-!
# Section 3, the canonical orbit: `α_h`, the action through order four

The order two of the action is `alpGauss (X - P_h Y)`, the order four is `stepSchurDelta` without the Haar term.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-! ### 1. Completing the square -/

section Square

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma alc_dot (B : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    ∑ i, ∑ j, B i j * (u i * v j) = u ⬝ᵥ (B *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma alc_square [DecidableEq κ] (K : ι → ι → ℝ) (Q : κ → ι → ℝ) (P : ι → κ → ℝ) (K' : κ → κ → ℝ)
    (hK : ∀ i j, K i j = K j i) (hAP : ∀ i y, ∑ j, (K i j + ∑ w, Q w i * Q w j) * P j y = Q y i)
    (hK' : ∀ y w, (if y = w then (1 : ℝ) else 0) - ∑ i, Q y i * P i w = K' y w) (ξ : ι → ℝ) (η : κ → ℝ) :
    ∑ i, ∑ j, K i j * (ξ i * ξ j) + ∑ y, (η y - ∑ i, Q y i * ξ i) ^ 2 - ∑ y, ∑ w, K' y w * (η y * η w) =
      ∑ i, ∑ j, (K i j + ∑ w, Q w i * Q w j) * ((ξ i - ∑ y, P i y * η y) * (ξ j - ∑ y, P j y * η y)) := by
  let Km : Matrix ι ι ℝ := Matrix.of K
  let Qm : Matrix κ ι ℝ := Matrix.of Q
  let Pm : Matrix ι κ ℝ := Matrix.of P
  let Km' : Matrix κ κ ℝ := Matrix.of K'
  let A : Matrix ι ι ℝ := Km + Qmᵀ * Qm
  have hA : ∀ i j, A i j = K i j + ∑ w, Q w i * Q w j := fun i j => by
    simp [A, Km, Qm, Matrix.mul_apply]
  have hAsym : Aᵀ = A := by
    ext i j
    rw [Matrix.transpose_apply, hA, hA, hK j i]
    congr 1
    exact Finset.sum_congr rfl fun w _ => mul_comm _ _
  have hAPm : A * Pm = Qmᵀ := by
    ext i y
    rw [Matrix.mul_apply]
    simp only [hA]
    exact hAP i y
  have hQP : Qm * Pm = 1 - Km' := by
    ext y w
    rw [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply]
    have h1 := hK' y w
    change ∑ i, Q y i * P i w = (if y = w then (1 : ℝ) else 0) - K' y w
    linarith
  have e1 : ∑ i, ∑ j, (K i j + ∑ w, Q w i * Q w j) * ((ξ i - ∑ y, P i y * η y) * (ξ j - ∑ y, P j y * η y)) =
      (ξ - Pm *ᵥ η) ⬝ᵥ (A *ᵥ (ξ - Pm *ᵥ η)) := by
    rw [← alc_dot]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hA]; rfl
  have e2 : A *ᵥ (Pm *ᵥ η) = Qmᵀ *ᵥ η := by rw [Matrix.mulVec_mulVec, hAPm]
  have e3 : ξ ⬝ᵥ (Qmᵀ *ᵥ η) = (Qm *ᵥ ξ) ⬝ᵥ η := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have e4 : (Pm *ᵥ η) ⬝ᵥ (A *ᵥ ξ) = (Qm *ᵥ ξ) ⬝ᵥ η := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAsym, e2, dotProduct_comm, e3]
  have e5 : (Pm *ᵥ η) ⬝ᵥ (Qmᵀ *ᵥ η) = η ⬝ᵥ η - η ⬝ᵥ (Km' *ᵥ η) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hQP, Matrix.sub_mulVec,
      Matrix.one_mulVec, sub_dotProduct, dotProduct_comm (Km' *ᵥ η)]
  have e6 : ξ ⬝ᵥ (A *ᵥ ξ) = ξ ⬝ᵥ (Km *ᵥ ξ) + (Qm *ᵥ ξ) ⬝ᵥ (Qm *ᵥ ξ) := by
    rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec ξ Qmᵀ,
      Matrix.vecMul_transpose]
  have e7 : ∑ y, (η y - ∑ i, Q y i * ξ i) ^ 2 =
      η ⬝ᵥ η - 2 * ((Qm *ᵥ ξ) ⬝ᵥ η) + (Qm *ᵥ ξ) ⬝ᵥ (Qm *ᵥ ξ) := by
    simp only [dotProduct]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    change (η y - (Qm *ᵥ ξ) y) ^ 2 = _
    ring
  have e8 : ∑ i, ∑ j, K i j * (ξ i * ξ j) = ξ ⬝ᵥ (Km *ᵥ ξ) := alc_dot Km ξ ξ
  have e9 : ∑ y, ∑ w, K' y w * (η y * η w) = η ⬝ᵥ (Km' *ᵥ η) := alc_dot Km' η η
  rw [e1, e7, e8, e9, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, e2, e3, e4, e5, e6]
  ring

end Square

/-! ### 2. The quartic form -/

section Quartic

variable {N : ℕ}

lemma alc_smul_pow (g : ℝ) (k : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    ((g : ℂ) • A) ^ k = ((g ^ k : ℝ) : ℂ) • A ^ k := by rw [smul_pow, Complex.ofReal_pow]

lemma alc_sum_smul {ι : Type*} (S : Finset ι) (b : ι → ℝ) (c : ℝ) (F : ι → Matrix (Fin N) (Fin N) ℂ) :
    ∑ p ∈ S, (b p : ℂ) • ((c : ℂ) • F p) = (c : ℂ) • ∑ p ∈ S, (b p : ℂ) • F p := by
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun p _ => smul_comm _ _ _

lemma alc_normSq_smul (c : ℝ) (A : Matrix (Fin N) (Fin N) ℂ) : frobNormSq ((c : ℂ) • A) = c ^ 2 * frobNormSq A := by
  unfold frobNormSq
  rw [frobInner_smul_left_oc, frobInner_smul_right_oc]; ring

lemma alc_E4_smul {ι : Type*} [Fintype ι] (K : ι → ι → ℝ) (X : ι → Matrix (Fin N) (Fin N) ℂ) (g : ℝ) :
    alcE4 K (fun i => (g : ℂ) • X i) = g ^ 4 * alcE4 K X := by
  unfold alcE4
  have h1 : ∀ i, frobInner (((g : ℂ) • X i) ^ 2) (∑ j, (K i j : ℂ) • ((g : ℂ) • X j) ^ 2) =
      g ^ 4 * frobInner (X i ^ 2) (∑ j, (K i j : ℂ) • X j ^ 2) := fun i => by
    simp only [alc_smul_pow]
    rw [alc_sum_smul, frobInner_smul_left_oc, frobInner_smul_right_oc]; ring
  have h2 : ∀ i, frobInner (∑ j, (K i j : ℂ) • ((g : ℂ) • X j)) (((g : ℂ) • X i) ^ 3) =
      g ^ 4 * frobInner (∑ j, (K i j : ℂ) • X j) (X i ^ 3) := fun i => by
    rw [alc_smul_pow, alc_sum_smul, frobInner_smul_left_oc, frobInner_smul_right_oc]; ring
  simp only [h1, h2, ← Finset.mul_sum]
  ring

lemma alc_poly_smul {L : ℕ} (b : Fin L × Fin L → ℝ) (V : Matrix (Fin N) (Fin N) ℂ)
    (X : Fin L × Fin L → Matrix (Fin N) (Fin N) ℂ) (g : ℝ) :
    obsChordQuarticPoly b ((g : ℂ) • V) (fun p => (g : ℂ) • X p) = g ^ 4 * obsChordQuarticPoly b V X := by
  have h3 : blockProjCubicRaw b (fun p => (g : ℂ) • X p) = ((g ^ 3 : ℝ) : ℂ) • blockProjCubicRaw b X := by
    unfold blockProjCubicRaw
    simp only [alc_smul_pow, alc_sum_smul]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_add, smul_sub]
    push_cast
    module
  unfold obsChordQuarticPoly
  simp only [h3, alc_sum_smul]
  rw [← smul_sub, alc_smul_pow]
  have h4 : ∀ B : Matrix (Fin N) (Fin N) ℂ, matAd ((g : ℂ) • V) ((g : ℂ) • B) = ((g ^ 2 : ℝ) : ℂ) • matAd V B := fun B => by
    unfold matAd
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    push_cast
    module
  rw [h4, alc_normSq_smul, frobInner_smul_left_oc, frobInner_smul_right_oc, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul]
  ring

end Quartic

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ : ℝ}

/-- The quartic form of the whole action. -/
noncomputable def alcA4 (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (spec : GroupObsSpec M L) (h n : ℕ) [NeZero n]
    {N : ℕ} (V : TorusSite n → Matrix (Fin N) (Fin N) ℂ) (X : TorusSite (n * L) → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  alcE4 (torusK fam h (n * L)) X + alcO4 spec n V X - alcE4 (torusK fam (h + 1) n) V

lemma alc_A4_smul (h n : ℕ) [NeZero n] {N : ℕ} (V : TorusSite n → Matrix (Fin N) (Fin N) ℂ)
    (X : TorusSite (n * L) → Matrix (Fin N) (Fin N) ℂ) (g : ℝ) :
    alcA4 fam spec h n (fun y => (g : ℂ) • V y) (fun x => (g : ℂ) • X x) = g ^ 4 * alcA4 fam spec h n V X := by
  unfold alcA4 alcO4
  rw [alc_E4_smul, alc_E4_smul]
  simp only [alc_poly_smul, ← Finset.mul_sum]
  ring

/-- **The quartic form is the quartic part of the step.** -/
lemma alc_A4_eq (hL : 6 ≤ L) (hw : ∀ p, spec.b_wt p = smoothL5BumpWeight L p) (h n : ℕ) [NeZero n]
    (V : TorusSite n → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (X : TorusSite (n * L) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hV : ∀ y, (V y)ᴴ = -V y)
    (hX : ∀ x, (X x)ᴴ = -X x) :
    stepSchurDelta M fam n (h + 1) 0 V X =
      alcA4 fam spec h n V X + (M.cG / 24) * ∑ x : TorusSite (n * L), frobNormSq (X x) := by
  have hid := physical_quartic_schur_square_identity
    (torusK fam h (n * L)) (torusQ smoothL5Profile1D L n) (torusP fam h n)
    (torusK_symm hL fam h (n * L)) (torus_AP_eq_Qstar hL fam h n) X V hX hV
  dsimp only [] at hid
  simp_rw [torus_I_sub_QP_eq_Knext hL fam h n] at hid
  have hob := obs_chord_quartic_eq_O4 M hL spec hw n V X hV hX
  dsimp only [] at hob
  have h1 : alcA4 fam spec h n V X = alcE4 (torusK fam h (n * L)) X + _ - alcE4 (torusK fam (h + 1) n) V :=
    congrArg (fun t => alcE4 (torusK fam h (n * L)) X + t - alcE4 (torusK fam (h + 1) n) V) hob
  rw [h1]
  exact congrArg (fun t => t + (M.cG / 24) * ∑ x : TorusSite (n * L), frobNormSq (X x)) hid.symm

/-- The quartic form on a ball. -/
lemma alc_A4_le (hT : IsLieFrame M T) (hL : 6 ≤ L) (hw : ∀ p, spec.b_wt p = smoothL5BumpWeight L p) (h n : ℕ)
    [NeZero n] : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R → ∀ (η : TorusSite n → Fin M.dim → ℝ)
      (ξ : TorusSite (n * L) → Fin M.dim → ℝ), ‖η‖ ≤ R → ‖ξ‖ ≤ R →
      |alcA4 fam spec h n (fun y => colMat T (η y)) (fun x => colMat T (ξ x))| ≤ C * R ^ 4 := by
  classical
  -- the unit ball
  have hunit : ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : TorusSite n → Fin M.dim → ℝ) (ξ : TorusSite (n * L) → Fin M.dim → ℝ),
      ‖η‖ ≤ 1 → ‖ξ‖ ≤ 1 →
        |alcA4 fam spec h n (fun y => colMat T (η y)) (fun x => colMat T (ξ x))| ≤ C := by
    let e := Fintype.equivFin ((TorusSite n × Fin M.dim) ⊕ (TorusSite (n * L) × Fin M.dim))
    let V : (Fin (Fintype.card ((TorusSite n × Fin M.dim) ⊕ (TorusSite (n * L) × Fin M.dim))) → ℝ) →
      TorusSite n → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun z y => colMat T fun a => z (e (.inl (y, a)))
    let X : (Fin (Fintype.card ((TorusSite n × Fin M.dim) ⊕ (TorusSite (n * L) × Fin M.dim))) → ℝ) →
      TorusSite (n * L) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun z x => colMat T fun a => z (e (.inr (x, a)))
    have hg : ∀ f : Fin M.dim → Fin (Fintype.card ((TorusSite n × Fin M.dim) ⊕ (TorusSite (n * L) × Fin M.dim))),
        MatGrowth 1 fun z => colMat T fun a => z (f a) := fun f => by
      unfold colMat
      refine MatGrowth.sum _ fun a i j => ?_
      simp only [Matrix.smul_apply, smul_eq_mul]
      simpa using (PolyGrowth.coord (f a)).ofReal.mul (PolyGrowth.const 0 (T a i j))
    have h1 : PolyGrowth 4 fun z => stepSchurDelta M fam n (h + 1) 0 (V z) (X z) :=
      stepSchurDelta_growth M fam n (h + 1) 0 (V := V) (X := X) (fun y => hg _) fun x => hg _
    have h2 : PolyGrowth 4 fun z => (M.cG / 24) * ∑ x : TorusSite (n * L), frobNormSq (X z x) :=
      PolyGrowth.const_mul _ (PolyGrowth.sum _ fun x =>
        ((hg fun a => e (.inr (x, a))).frobInner (hg fun a => e (.inr (x, a)))).mono (by norm_num))
    obtain ⟨-, C, hC, hb⟩ := h1.sub h2
    refine ⟨C * 2 ^ 4, by positivity, fun η ξ hη hξ => ?_⟩
    let z : Fin (Fintype.card ((TorusSite n × Fin M.dim) ⊕ (TorusSite (n * L) × Fin M.dim))) → ℝ := fun i =>
      Sum.elim (fun p : TorusSite n × Fin M.dim => η p.1 p.2) (fun p : TorusSite (n * L) × Fin M.dim => ξ p.1 p.2)
        (e.symm i)
    have hz : ‖z‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
      change ‖Sum.elim (fun p : TorusSite n × Fin M.dim => η p.1 p.2)
        (fun p : TorusSite (n * L) × Fin M.dim => ξ p.1 p.2) (e.symm i)‖ ≤ 1
      rcases e.symm i with p | p
      · exact ((norm_le_pi_norm (η p.1) p.2).trans (norm_le_pi_norm η p.1)).trans hη
      · exact ((norm_le_pi_norm (ξ p.1) p.2).trans (norm_le_pi_norm ξ p.1)).trans hξ
    have hVz : V z = fun y => colMat T (η y) := by
      funext y
      change colMat T (fun a => z (e (.inl (y, a)))) = _
      congr 1; funext a; simp [z]
    have hXz : X z = fun x => colMat T (ξ x) := by
      funext x
      change colMat T (fun a => z (e (.inr (x, a)))) = _
      congr 1; funext a; simp [z]
    have h3 := hb z
    have h4 := alc_A4_eq (fam := fam) (spec := spec) hL hw h n (V z) (X z) (fun y => alc_colMat_skew hT _)
      (fun x => alc_colMat_skew hT _)
    have h5 : |alcA4 fam spec h n (V z) (X z)| ≤ C * (1 + ‖z‖) ^ 4 := by
      rw [eq_sub_of_add_eq h4.symm]
      exact h3
    rw [hVz, hXz] at h5
    refine h5.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 4) hC)
  obtain ⟨C, hC, hb⟩ := hunit
  refine ⟨C, hC, fun R hR η ξ hη hξ => ?_⟩
  have hsc : ∀ {S : Type} [Fintype S] (ζ : S → Fin M.dim → ℝ), ‖ζ‖ ≤ R →
      (∀ s, ζ s = fun a => R * (R⁻¹ * ζ s a)) ∧ ‖(fun s a => R⁻¹ * ζ s a : S → Fin M.dim → ℝ)‖ ≤ 1 := by
    intro S _ ζ hζ
    have h1 : ∀ s a, |ζ s a| ≤ R := fun s a =>
      ((norm_le_pi_norm (ζ s) a).trans (norm_le_pi_norm ζ s)).trans hζ
    refine ⟨fun s => funext fun a => ?_, (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun s =>
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a => ?_⟩
    · rcases hR.eq_or_lt with h0 | h0
      · have h2 := h1 s a
        rw [← h0] at h2 ⊢
        rw [zero_mul]; exact abs_nonpos_iff.mp h2
      · rw [mul_inv_cancel_left₀ h0.ne']
    · rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg hR]
      exact inv_mul_le_one_of_le₀ (h1 s a) hR
  obtain ⟨e1, n1⟩ := hsc η hη
  obtain ⟨e2, n2⟩ := hsc ξ hξ
  have h1 : alcA4 fam spec h n (fun y => colMat T (η y)) (fun x => colMat T (ξ x)) =
      R ^ 4 * alcA4 fam spec h n (fun y => colMat T fun a => R⁻¹ * η y a) (fun x => colMat T fun a => R⁻¹ * ξ x a) := by
    rw [← alc_A4_smul]
    simp only [← alc_colMat_smul]
    simp only [← e1, ← e2]
  rw [h1, abs_mul, abs_of_nonneg (pow_nonneg hR 4), mul_comm]
  exact mul_le_mul_of_nonneg_right (hb _ _ n1 n2) (pow_nonneg hR 4)

/-! ### 3. The action -/

/-- **The action through order four**, before scaling. -/
theorem alc_action0 (H : TorCtx M T L fam spec τ) (h n : ℕ) [NeZero n] :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ R : ℝ, 0 ≤ R → R ≤ r → ∀ (η : TorusSite n → Fin M.dim → ℝ)
      (ξ : TorusSite (n * L) → Fin M.dim → ℝ), ‖η‖ ≤ R → ‖ξ‖ ≤ R →
      |alpAction fam spec h n (cfgOf T η) (cfgOf T ξ) - alpGauss fam h n (fun x a => ξ x a - alpPred fam h n η x a) -
        alcA4 fam spec h n (fun y => colMat T (η y)) (fun x => colMat T (ξ x))| ≤ C * R ^ 5 := by
  have hT := H.frame
  have hL := H.six
  obtain ⟨C₁, hC₁, h1⟩ := alc_kin (T := T) (fam := fam) hT hL h (n * L)
  obtain ⟨C₂, r, hC₂, hr, h2⟩ := alc_obs (T := T) (spec := spec) hT hL H.wt n
  obtain ⟨C₃, hC₃, h3⟩ := alc_kin (T := T) (fam := fam) hT hL (h + 1) n
  refine ⟨C₁ + C₂ + C₃, min r 1, by positivity, lt_min hr one_pos, fun R hR hRr η ξ hη hξ => ?_⟩
  have hR1 : R ≤ 1 := hRr.trans (min_le_right _ _)
  have h65 : ∀ {C t : ℝ}, 0 ≤ C → 0 ≤ t → t ≤ R → C * t ^ 6 ≤ C * R ^ 5 := fun hC ht htR =>
    mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ ht htR 6).trans (pow_le_pow_of_le_one hR hR1 (by norm_num))) hC
  have k1 := (h1 ξ (hξ.trans hR1)).trans (h65 hC₁ (norm_nonneg _) hξ)
  have k2 := h2 R hR (hRr.trans (min_le_left _ _)) η ξ hη hξ
  have k3 := (h3 η (hη.trans hR1)).trans (h65 hC₃ (norm_nonneg _) hη)
  have hq : alpGauss fam h n (fun x a => ξ x a - alpPred fam h n η x a) =
      (1 / 2) * ∑ a, ∑ x, ∑ y, torusK fam h (n * L) x y * (ξ x a * ξ y a) +
        (1 / 2) * ∑ a, ∑ y, (η y a - ∑ x, torusQ smoothL5Profile1D L n y x * ξ x a) ^ 2 -
        (1 / 2) * ∑ a, ∑ x, ∑ y, torusK fam (h + 1) n x y * (η x a * η y a) := by
    rw [← mul_add, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    unfold alpGauss
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    exact (alc_square (torusK fam h (n * L)) (torusQ smoothL5Profile1D L n) (torusP fam h n) (torusK fam (h + 1) n)
      (torusK_symm hL fam h (n * L)) (torus_AP_eq_Qstar hL fam h n) (torus_I_sub_QP_eq_Knext hL fam h n)
      (fun x => ξ x a) (fun y => η y a)).symm
  rw [hq]
  unfold alpAction alcA4
  rw [abs_le] at k1 k2 k3 ⊢
  have h7 : (C₁ + C₂ + C₃) * R ^ 5 = C₁ * R ^ 5 + C₂ * R ^ 5 + C₃ * R ^ 5 := by ring
  rw [h7]
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2]

lemma alc_gauss_smul (h n : ℕ) [NeZero n] (g : ℝ) (Y : TorusSite n → Fin M.dim → ℝ)
    (X : TorusSite (n * L) → Fin M.dim → ℝ) :
    alpGauss fam h n (fun x a => g * X x a - alpPred fam h n (fun y a => g * Y y a) x a) =
      g ^ 2 * alpGauss fam h n (fun x a => X x a - alpPred fam h n Y x a) := by
  have h1 : ∀ x a, alpPred fam h n (fun y a => g * Y y a) x a = g * alpPred fam h n Y x a := fun x a => by
    unfold alpPred
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  unfold alpGauss
  simp only [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- **The action in the chart `exp(g X)`.** -/
theorem alc_action (H : TorCtx M T L fam spec τ) (h n : ℕ) [NeZero n] :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ g R : ℝ, 0 < g → 0 ≤ R → R ≤ r → ∀ (Y : TorusSite n → Fin M.dim → ℝ)
      (X : TorusSite (n * L) → Fin M.dim → ℝ), ‖(fun y a => g * Y y a : TorusSite n → Fin M.dim → ℝ)‖ ≤ R →
      ‖(fun x a => g * X x a : TorusSite (n * L) → Fin M.dim → ℝ)‖ ≤ R →
      |(g ^ 2)⁻¹ * alpAction fam spec h n (cfgOf T fun y a => g * Y y a) (cfgOf T fun x a => g * X x a) -
          alpGauss fam h n (fun x a => X x a - alpPred fam h n Y x a) -
          g ^ 2 * (stepSchurDelta M fam n (h + 1) 0 (fun y => colMat T (Y y)) (fun x => colMat T (X x)) -
            M.cG / 24 * ∑ x, ∑ a, X x a ^ 2)| ≤ (g ^ 2)⁻¹ * (C * R ^ 5) ∧
        |g ^ 2 * (stepSchurDelta M fam n (h + 1) 0 (fun y => colMat T (Y y)) (fun x => colMat T (X x)) -
            M.cG / 24 * ∑ x, ∑ a, X x a ^ 2)| ≤ (g ^ 2)⁻¹ * (C * R ^ 4) := by
  have hT := H.frame
  obtain ⟨C₁, r, hC₁, hr, h1⟩ := alc_action0 H h n
  obtain ⟨C₂, hC₂, h2⟩ := alc_A4_le (T := T) (fam := fam) (spec := spec) hT H.six H.wt h n
  refine ⟨C₁ + C₂, r, by positivity, hr, fun g R hg hR hRr Y X hY hX => ?_⟩
  have hg2 : 0 < g ^ 2 := by positivity
  have e1 : stepSchurDelta M fam n (h + 1) 0 (fun y => colMat T (Y y)) (fun x => colMat T (X x)) -
      M.cG / 24 * ∑ x, ∑ a, X x a ^ 2 = alcA4 fam spec h n (fun y => colMat T (Y y)) (fun x => colMat T (X x)) := by
    have h3 : ∑ x, frobNormSq (colMat T (X x)) = ∑ x, ∑ a, X x a ^ 2 :=
      Finset.sum_congr rfl fun x _ => frobNormSq_lieElt hT.orth (X x)
    have h4 := alc_A4_eq (fam := fam) (spec := spec) H.six H.wt h n (fun y => colMat T (Y y)) (fun x => colMat T (X x))
      (fun y => alc_colMat_skew hT _) (fun x => alc_colMat_skew hT _)
    exact sub_eq_of_eq_add (h4.trans (by rw [h3]))
  have e2 : alcA4 fam spec h n (fun y => colMat T fun a => g * Y y a) (fun x => colMat T fun a => g * X x a) =
      g ^ 4 * alcA4 fam spec h n (fun y => colMat T (Y y)) (fun x => colMat T (X x)) := by
    simp only [alc_colMat_smul]
    exact alc_A4_smul h n _ _ g
  have k1 := h1 R hR hRr _ _ hY hX
  have k2 := h2 R hR _ _ hY hX
  rw [e2] at k1 k2
  rw [alc_gauss_smul] at k1
  rw [e1]
  set A := alcA4 fam spec h n (fun y => colMat T (Y y)) (fun x => colMat T (X x))
  have hle : ∀ k, C₁ * R ^ k ≤ (C₁ + C₂) * R ^ k ∧ C₂ * R ^ k ≤ (C₁ + C₂) * R ^ k := fun k =>
    ⟨mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hR k),
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hR k)⟩
  constructor
  · have h3 : (g ^ 2)⁻¹ * alpAction fam spec h n (cfgOf T fun y a => g * Y y a) (cfgOf T fun x a => g * X x a) -
        alpGauss fam h n (fun x a => X x a - alpPred fam h n Y x a) - g ^ 2 * A =
        (g ^ 2)⁻¹ * (alpAction fam spec h n (cfgOf T fun y a => g * Y y a) (cfgOf T fun x a => g * X x a) -
          g ^ 2 * alpGauss fam h n (fun x a => X x a - alpPred fam h n Y x a) - g ^ 4 * A) := by
      field_simp
    rw [h3, abs_mul, abs_of_pos (inv_pos.mpr hg2)]
    exact mul_le_mul_of_nonneg_left (k1.trans (hle 5).1) (inv_pos.mpr hg2).le
  · have h3 : g ^ 2 * A = (g ^ 2)⁻¹ * (g ^ 4 * A) := by field_simp
    rw [h3, abs_mul, abs_of_pos (inv_pos.mpr hg2)]
    exact mul_le_mul_of_nonneg_left (k2.trans (hle 4).2) (inv_pos.mpr hg2).le

end PCMMassGap
