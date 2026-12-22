-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitTc30B
import Mathlib

/-!
# Section 3, the canonical orbit: the right side of the canonical step

The new lists with their couplings and the kinetic energy have the same form `g⁻² E + I + g² J` as the anchored vertex. `rhsC` is the
coefficient of `g ^ (j + 1)`. `canonicalStep_of_identity` reduces the canonical step to an identity at fields that vanish at the anchor.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-! ### 0. Two estimates for real numbers -/

/-- The inverse of the coupling `t⁻² + α + κ t²`. -/
lemma inverse_coupling {α κ t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hta : t * (2 * (|α| + |κ| + 1)) ≤ 1) :
    |((t ^ 2)⁻¹ + α + κ * t ^ 2)⁻¹ - t ^ 2| ≤ 2 * (|α| + |κ|) * t ^ 4 := by
  set a : ℝ := |α| + |κ| with ha
  have ha0 : 0 ≤ a := by positivity
  set b : ℝ := (t ^ 2)⁻¹ + α + κ * t ^ 2 with hb
  have ht2 : 0 < t ^ 2 := by positivity
  have ht2' : t ^ 2 ≤ 1 := pow_le_one₀ ht.le ht1
  have h1 : |α + κ * t ^ 2| ≤ a := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos ht2, ha]
    exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg κ) ht2')
  have hsmall : |t ^ 2 * (α + κ * t ^ 2)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos ht2]
    have h2 : t ^ 2 * |α + κ * t ^ 2| ≤ t * a := by
      calc _ ≤ t ^ 2 * a := mul_le_mul_of_nonneg_left h1 ht2.le
        _ ≤ t * a := mul_le_mul_of_nonneg_right (by nlinarith) ha0
    nlinarith
  have hbt : t ^ 2 * b = 1 + t ^ 2 * (α + κ * t ^ 2) := by
    have h2 := mul_inv_cancel₀ ht2.ne'
    rw [hb]; linear_combination h2
  have hbpos : 1 / 2 ≤ t ^ 2 * b := by rw [hbt]; have := (abs_le.mp hsmall).1; linarith
  have hb0 : b ≠ 0 := by intro h0; rw [h0, mul_zero] at hbpos; linarith
  have h3 : b⁻¹ - t ^ 2 = -(t ^ 2 * (t ^ 2 * (α + κ * t ^ 2))) / (t ^ 2 * b) := by
    rw [eq_div_iff (ne_of_gt (by linarith : 0 < t ^ 2 * b))]
    have hbi := inv_mul_cancel₀ hb0
    linear_combination t ^ 2 * hbi - t ^ 2 * hbt
  rw [h3, abs_div, abs_neg, abs_of_pos (by linarith : 0 < t ^ 2 * b), div_le_iff₀ (by linarith), abs_mul, abs_mul,
    abs_of_pos ht2]
  calc t ^ 2 * (t ^ 2 * |α + κ * t ^ 2|) ≤ t ^ 2 * (t ^ 2 * a) := by gcongr
    _ = 2 * a * t ^ 4 * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbpos (by positivity)

/-- Collection of the errors of the three parts. -/
lemma collect_orders {t E₀ I₀ J₀ X E3 E4 E5 E6 I1 I2 I3 I4 I5 I6 J1 J2 J3 J4 J5 J6 C₁ C₂ C₃ C₅ : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hE : |E₀ - (t ^ 3 * E3 + t ^ 4 * E4 + t ^ 5 * E5 + t ^ 6 * E6)| ≤ C₁ * t ^ 7)
    (hI : |I₀ - (t ^ 1 * I1 + t ^ 2 * I2 + t ^ 3 * I3 + t ^ 4 * I4 + t ^ 5 * I5 + t ^ 6 * I6)| ≤ C₂ * t ^ 7)
    (hJ : |J₀ - (t ^ 1 * J1 + t ^ 2 * J2 + t ^ 3 * J3 + t ^ 4 * J4 + t ^ 5 * J5 + t ^ 6 * J6)| ≤ C₃ * t ^ 7)
    (h5 : |I5| ≤ C₂) (h6 : |I6| ≤ C₂) (j3 : |J3| ≤ C₃) (j4 : |J4| ≤ C₃) (j5 : |J5| ≤ C₃) (j6 : |J6| ≤ C₃)
    (hX : |X| ≤ C₅ * t ^ 5) :
    |(t ^ 2)⁻¹ * E₀ + I₀ + t ^ 2 * J₀ + X - ((t ^ 2)⁻¹ * (t ^ 3 * E3 + t ^ 4 * E4 + t ^ 5 * E5 + t ^ 6 * E6) +
      (t ^ 1 * I1 + t ^ 2 * I2 + t ^ 3 * I3 + t ^ 4 * I4) + t ^ 2 * (t ^ 1 * J1 + t ^ 2 * J2))| ≤
        (C₁ + 3 * C₂ + 5 * C₃ + C₅) * t ^ 5 := by
  have ht2 : 0 < t ^ 2 := by positivity
  have hp : ∀ n, 5 ≤ n → t ^ n ≤ t ^ 5 := fun n hn => pow_le_pow_of_le_one ht.le ht1 hn
  have hp0 : ∀ n, 0 ≤ t ^ n := fun n => pow_nonneg ht.le n
  have hb5 : ∀ (n : ℕ) (x K : ℝ), 5 ≤ n → |x| ≤ K → |t ^ n * x| ≤ K * t ^ 5 := fun n x K hn hx => by
    rw [abs_mul, abs_of_nonneg (hp0 n), mul_comm]
    exact mul_le_mul hx (hp n hn) (hp0 n) ((abs_nonneg x).trans hx)
  set XE := E₀ - (t ^ 3 * E3 + t ^ 4 * E4 + t ^ 5 * E5 + t ^ 6 * E6) with hXE
  set XI := I₀ - (t ^ 1 * I1 + t ^ 2 * I2 + t ^ 3 * I3 + t ^ 4 * I4 + t ^ 5 * I5 + t ^ 6 * I6) with hXI
  set XJ := J₀ - (t ^ 1 * J1 + t ^ 2 * J2 + t ^ 3 * J3 + t ^ 4 * J4 + t ^ 5 * J5 + t ^ 6 * J6) with hXJ
  have p1 : |(t ^ 2)⁻¹ * XE| ≤ C₁ * t ^ 5 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr ht2), inv_mul_le_iff₀ ht2]
    exact hE.trans (le_of_eq (by ring))
  have p2 : |XI| ≤ C₂ * t ^ 5 := hI.trans (mul_le_mul_of_nonneg_left (hp 7 (by norm_num)) hC₂)
  have p3 : |t ^ 2 * XJ| ≤ C₃ * t ^ 5 := by
    rw [abs_mul, abs_of_pos ht2]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht.le ht1)).trans
      (hJ.trans (mul_le_mul_of_nonneg_left (hp 7 (by norm_num)) hC₃))
  have key : (t ^ 2)⁻¹ * E₀ + I₀ + t ^ 2 * J₀ + X - ((t ^ 2)⁻¹ * (t ^ 3 * E3 + t ^ 4 * E4 + t ^ 5 * E5 + t ^ 6 * E6) +
      (t ^ 1 * I1 + t ^ 2 * I2 + t ^ 3 * I3 + t ^ 4 * I4) + t ^ 2 * (t ^ 1 * J1 + t ^ 2 * J2)) =
      (t ^ 2)⁻¹ * XE + XI + t ^ 5 * I5 + t ^ 6 * I6 + t ^ 2 * XJ + t ^ 5 * J3 + t ^ 6 * J4 + t ^ 7 * J5 + t ^ 8 * J6 +
        X := by rw [hXE, hXI, hXJ]; ring
  rw [key]
  have q1 := abs_le.mp (hb5 5 _ _ le_rfl h5)
  have q2 := abs_le.mp (hb5 6 _ _ (by norm_num) h6)
  have q3 := abs_le.mp (hb5 5 _ _ le_rfl j3)
  have q4 := abs_le.mp (hb5 6 _ _ (by norm_num) j4)
  have q5 := abs_le.mp (hb5 7 _ _ (by norm_num) j5)
  have q6 := abs_le.mp (hb5 8 _ _ (by norm_num) j6)
  have r1 := abs_le.mp p1
  have r2 := abs_le.mp p2
  have r3 := abs_le.mp p3
  have r4 := abs_le.mp hX
  have hexp : (C₁ + 3 * C₂ + 5 * C₃ + C₅) * t ^ 5 = C₁ * t ^ 5 + 3 * (C₂ * t ^ 5) + 5 * (C₃ * t ^ 5) + C₅ * t ^ 5 := by ring
  rw [hexp, abs_le]
  constructor
  · linarith [q1.1, q2.1, q3.1, q4.1, q5.1, q6.1, r1.1, r2.1, r3.1, r4.1]
  · linarith [q1.2, q2.2, q3.2, q4.2, q5.2, q6.2, r1.2, r2.2, r3.2, r4.2]

/-- Size of an expansion that starts at order two. -/
lemma order_two_size {t Q₀ Q2 Q3 Q4 Q5 Q6 C : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hC : 0 ≤ C)
    (hQ : |Q₀ - (t ^ 2 * Q2 + t ^ 3 * Q3 + t ^ 4 * Q4 + t ^ 5 * Q5 + t ^ 6 * Q6)| ≤ C * t ^ 7) (h2 : |Q2| ≤ C)
    (h3 : |Q3| ≤ C) (h4 : |Q4| ≤ C) (h5 : |Q5| ≤ C) (h6 : |Q6| ≤ C) : |Q₀| ≤ 6 * C * t ^ 2 := by
  have hp : ∀ n, 2 ≤ n → t ^ n ≤ t ^ 2 := fun n hn => pow_le_pow_of_le_one ht.le ht1 hn
  have hp0 : ∀ n, 0 ≤ t ^ n := fun n => pow_nonneg ht.le n
  have hb : ∀ (n : ℕ) (x : ℝ), 2 ≤ n → |x| ≤ C → |t ^ n * x| ≤ C * t ^ 2 := fun n x hn hx => by
    rw [abs_mul, abs_of_nonneg (hp0 n), mul_comm]
    exact mul_le_mul hx (hp n hn) (hp0 n) hC
  have q2 := abs_le.mp (hb 2 _ le_rfl h2)
  have q3 := abs_le.mp (hb 3 _ (by norm_num) h3)
  have q4 := abs_le.mp (hb 4 _ (by norm_num) h4)
  have q5 := abs_le.mp (hb 5 _ (by norm_num) h5)
  have q6 := abs_le.mp (hb 6 _ (by norm_num) h6)
  have q7 := abs_le.mp (hQ.trans (mul_le_mul_of_nonneg_left (hp 7 (by norm_num)) hC))
  rw [abs_le]
  constructor
  · linarith [q2.1, q3.1, q4.1, q5.1, q6.1, q7.1]
  · linarith [q2.2, q3.2, q4.2, q5.2, q6.2, q7.2]

section Rhs

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ : ℝ}

/-! ### 1. The functions of the coarse field -/

lemma hasT_color (hT : IsLieFrame M T) (hσ : 0 ≤ σ) {n : ℕ} (c : ColorList M n σ) :
    HasT fun Y => evalColor T c (fun _ => True) (cfgC T Y) :=
  hasT_of_UT (uListC (T := T) (σ := σ) (β := weightedL1Norm c) (ρ₁ := 0) hT le_rfl (by norm_num) n)
    (x := ⟨0, le_rfl, c, c, fun S => by simpa [pairNorm_diag] using colorList_sum_le hσ c S⟩) fun Y => rfl

lemma hasT_quad (hT : IsLieFrame M T) (hσ : 0 ≤ σ) (c : FullQuadCoeffSpace σ) :
    HasT fun Y => evalQuad T c (fun _ => True) (cfgC T Y) :=
  hasT_of_UT (uQuadC (T := T) (σ := σ) (β := weightedL1Norm c) (ρ₁ := 0) hT le_rfl (by norm_num))
    (x := ⟨0, le_rfl, c, c, fun S => by simpa [pairNorm_diag, dotP] using quadList_sum_le hσ c S⟩) fun Y => rfl

lemma hasT_kin (H : StepCtx M T L fam spec τ) (h : ℕ) : HasT (orbKin fam h T) := by
  obtain ⟨B, r, hB, hr, hr1, h1⟩ := uKinC H le_rfl H.τ_pos.le
  obtain ⟨P, hP⟩ := h1 ⟨h, 0, le_rfl, by norm_num⟩
  -- the first component on both sides
  refine hasT_of_UT (X := Unit) (A := fun _ => 0) (hA := fun _ => le_rfl) (ρ := 0) (hρ := le_rfl)
    (F := fun _ Y => (orbKin fam h T Y, orbKin fam h T Y)) ⟨B, r, hB, hr, hr1, fun _ => ?_⟩ (x := ()) fun Y => rfl
  let q : RPair → RPair := fun x => (x.1, x.1)
  have hq : ∀ x, pairNorm 0 (q x) ≤ pairNorm 0 x := fun x => by
    rw [pairNorm_diag]; exact (norm_fst_le x).trans (norm_le_pairNorm le_rfl x)
  let Q : ℕ → Fam (CLeg M.dim) := fun j => ⟨(P j).ι, fun i => q ((P j).a i), (P j).m⟩
  have hev : ∀ j ≤ 6, ∀ ζ : CLeg M.dim → ℝ, (∃ R : ℝ, ∀ y, |ζ y| ≤ R) → (Q j).ev ζ = q ((P j).ev ζ) := fun j hj ζ hζ => by
    have hs := Fam.summable_term_deg (N := j) le_rfl (fun y => one_le_cwt le_rfl y) (hP.norm j hj)
      (fun i _ => (hP.homog j i).le) hζ
    have h2 := hs.hasSum.map (AddMonoidHom.fst ℝ ℝ) continuous_fst
    exact (h2.prodMk h2).tsum_eq
  refine ⟨Q, ⟨fun j i => hP.homog j i, fun j hj S => ?_, fun ζ s hs hs1 h3 h4 => ?_⟩⟩
  · exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hq _)
      (mprod_nonneg (fun y => (cwt_pos 0 y).le) _)).trans (hP.norm j hj S)
  · have h5 := hP.rem ζ s hs hs1 h3 h4
    have h6 : (orbKin fam h T ζ, orbKin fam h T ζ) - ∑ j ∈ Finset.range (6 + 1), (Q j).ev ζ =
        q ((orbKin fam h T ζ, orbKin fam (h + 1) T ζ) - ∑ j ∈ Finset.range (6 + 1), (P j).ev ζ) := by
      have h7 : ∀ j ∈ Finset.range (6 + 1), (Q j).ev ζ = q ((P j).ev ζ) := fun j hj =>
        hev j (by have := Finset.mem_range.mp hj; omega) ζ ⟨r, h3⟩
      rw [Finset.sum_congr rfl h7]
      ext <;> simp [q, Prod.fst_sum, Prod.snd_sum]
    change ‖(orbKin fam h T ζ, orbKin fam h T ζ) - _‖ ≤ _
    rw [h6]
    refine le_trans ?_ h5
    simp only [q, Prod.norm_def, max_self]
    exact le_max_left _ _

/-- The part with the factor `g⁻²`. -/
noncomputable def eC (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (l : CanonLists M σ)
    (Y : CLeg M.dim → ℝ) : ℝ :=
  evalColor T l.P4 (fun _ => True) (cfgC T Y) + evalColor T l.P5 (fun _ => True) (cfgC T Y) +
    evalColor T l.P6 (fun _ => True) (cfgC T Y)

/-- The part without factor. -/
noncomputable def iC (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (l : CanonLists M σ) (α : ℝ) (Y : CLeg M.dim → ℝ) : ℝ :=
  evalQuad T l.I2 (fun _ => True) (cfgC T Y) + evalColor T l.I3 (fun _ => True) (cfgC T Y) +
    evalColor T l.I4 (fun _ => True) (cfgC T Y) + α * (orbKin fam h T Y + eC T l Y)

/-- The part with the factor `g²`. -/
noncomputable def jC (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (l : CanonLists M σ) (κ : ℝ) (Y : CLeg M.dim → ℝ) : ℝ :=
  evalQuad T l.J2 (fun _ => True) (cfgC T Y) + κ * (orbKin fam h T Y + eC T l Y)

lemma hasT_eC (hT : IsLieFrame M T) (hσ : 0 ≤ σ) (l : CanonLists M σ) : HasT (eC T l) :=
  ((hasT_color hT hσ l.P4).add (hasT_color hT hσ l.P5)).add (hasT_color hT hσ l.P6)

lemma hasT_iC (H : StepCtx M T L fam spec τ) (hσ : 0 ≤ σ) (h : ℕ) (l : CanonLists M σ) (α : ℝ) :
    HasT (iC fam h T l α) :=
  (((hasT_quad H.frame hσ l.I2).add (hasT_color H.frame hσ l.I3)).add (hasT_color H.frame hσ l.I4)).add
    (((hasT_kin H h).add (hasT_eC H.frame hσ l)).smul α)

lemma hasT_jC (H : StepCtx M T L fam spec τ) (hσ : 0 ≤ σ) (h : ℕ) (l : CanonLists M σ) (κ : ℝ) :
    HasT (jC fam h T l κ) :=
  (hasT_quad H.frame hσ l.J2).add (((hasT_kin H h).add (hasT_eC H.frame hσ l)).smul κ)

/-- **Coefficient of `g ^ (j + 1)`** of the right side. -/
noncomputable def rhsC (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (l : CanonLists M σ) (α κ : ℝ) (j : Fin 4)
    (U : CLeg M.dim → ℝ) : ℝ :=
  tc (eC T l) (j + 3) U + tc (iC fam h T l α) (j + 1) U + if (j : ℕ) = 0 then 0 else tc (jC fam h T l κ) (j - 1) U

/-! ### 2. Low orders -/

variable {D : (CLeg M.dim → ℝ) → Prop}

lemma ord_color (hT : IsLieFrame M T) (hσ : 0 ≤ σ) {n : ℕ} (c : ColorList M n σ) :
    UO D w1 n fun (_ : Unit) Y => evalColor T c (fun _ => True) (cfgC T Y) := by
  have hf : ∀ i : Fin n, UO D w1 1 fun (x : (Fin n → Fin M.dim) × (Fin n → LatticeSite)) Y =>
      relCoord M T (cfgC T Y) (x.2 i) (x.1 i) := fun i =>
    UO.choose (fun a => (ord_relC (D := D) hT a).move1
      fun x : (Fin n → Fin M.dim) × (Fin n → LatticeSite) => x.2 i) fun x => x.1 i
  have h1 := UO.fprod (D := D) Finset.univ fun i _ => hf i
  rw [Finset.card_univ, Fintype.card_fin] at h1
  refine (h1.ksum1 (Y := Unit) (κ := (Fin n → Fin M.dim) × (Fin n → LatticeSite)) (fun _ p => p)
    (fun _ p => c.coeff p) (fun _ S => colorList_sum_le hσ c S)).congr fun _ Y _ _ => ?_
  unfold evalColor; simp only [ite_true]

/-- Coefficients below the order vanish. -/
lemma tc_of_order {F : (CLeg M.dim → ℝ) → ℝ} (hF : HasT F) {n : ℕ} (hn : n ≤ 7)
    (ho : UO (fun _ => True) w1 n fun (_ : Unit) ζ => F ζ) {U : CLeg M.dim → ℝ} (hU : ∃ R : ℝ, ∀ y, |U y| ≤ R) :
    ∀ j < n, tc F j U = 0 := fun j hj => by
  have hT := hF.choose_spec.choose_spec.choose_spec
  have h1 := hT.2.2.low_zero le_rfl (fun y => one_le_cwt le_rfl y) hT.1 (LinearMap.fst ℝ ℝ ℝ) abs_fst_le
    (D := fun _ => True) (fun _ _ _ => trivial) hn ho j hj U trivial hU
  rw [← tc_eq hT.2.2 (fun y => one_le_cwt le_rfl y) hT.1 hT.2.1 (LinearMap.fst ℝ ℝ ℝ) abs_fst_le hF (fun Y => rfl) hU
    (by omega)]
  exact h1

lemma tc_const {F : (CLeg M.dim → ℝ) → ℝ} (hF : HasT F) (h0 : F (fun _ => 0) = 0) {U : CLeg M.dim → ℝ}
    (hU : ∃ R : ℝ, ∀ y, |U y| ≤ R) : tc F 0 U = 0 := by
  have hT := hF.choose_spec.choose_spec.choose_spec
  rw [← tc_eq hT.2.2 (fun y => one_le_cwt le_rfl y) hT.1 hT.2.1 (LinearMap.fst ℝ ℝ ℝ) abs_fst_le hF (fun Y => rfl) hU
    (by omega), hT.2.2.ev_zero hT.1.le U, h0]
  rfl

lemma tc_eC_low (hT : IsLieFrame M T) (hσ : 0 ≤ σ) (l : CanonLists M σ) {U : CLeg M.dim → ℝ}
    (hU : ∃ R : ℝ, ∀ y, |U y| ≤ R) : ∀ j < 4, tc (eC T l) j U = 0 :=
  tc_of_order (hasT_eC hT hσ l) (by norm_num) (((ord_color hT hσ l.P4).add
    ((ord_color hT hσ l.P5).mono (by norm_num))).add ((ord_color hT hσ l.P6).mono (by norm_num))) hU

lemma cfgC_zero : cfgC T (fun _ => 0) = fun _ => 1 := by
  funext z; exact expG_zero M T

lemma kinC_zero (h : ℕ) : orbKin fam h T (fun _ => 0) = 0 := by
  have h1 : ∀ g e, rowC fam h T (fun _ => 0) g e = 0 := fun g e => by
    unfold rowC
    have h2 : (expMat T fun _ : Fin M.dim => (0 : ℝ)) = 1 := expMat_zero T
    simp only [h2]
    rw [ksM_const, X_row_sum_zero]; simp
  unfold orbKin
  simp only [h1]
  unfold frobNormSq frobInner; simp

lemma eC_zero (l : CanonLists M σ) : eC T l (fun _ => 0) = 0 := by
  unfold eC
  rw [cfgC_zero, evalColor_one (by norm_num), evalColor_one (by norm_num), evalColor_one (by norm_num)]; norm_num

lemma iC_zero (h : ℕ) (l : CanonLists M σ) (α : ℝ) : iC fam h T l α (fun _ => 0) = 0 := by
  unfold iC
  rw [kinC_zero, eC_zero, cfgC_zero, evalQuad_one, evalColor_one (by norm_num), evalColor_one (by norm_num)]; norm_num

lemma jC_zero (h : ℕ) (l : CanonLists M σ) (κ : ℝ) : jC fam h T l κ (fun _ => 0) = 0 := by
  unfold jC
  rw [kinC_zero, eC_zero, cfgC_zero, evalQuad_one]; norm_num

/-! ### 3. Expansion of the right side -/

/-- The right side of the canonical step without the constants. -/
noncomputable def rhsF (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (l : CanonLists M σ) (α κ t : ℝ)
    (U : CLeg M.dim → ℝ) : ℝ :=
  (α + κ * t ^ 2) * orbKin fam h T (fun y => t * U y) +
    listsAt T l ((t ^ 2)⁻¹ + α + κ * t ^ 2) (fun _ => True) (cfgC T fun y => t * U y)

/-- **Expansion of the right side through order four**, uniform on bounded fields. -/
theorem rhsF_expansion (H : StepCtx M T L fam spec τ) (hσ : 0 ≤ σ) (h : ℕ) (l : CanonLists M σ) (α κ : ℝ) {R : ℝ}
    (hR : 1 ≤ R) : ∃ C t₀ : ℝ, 0 ≤ C ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧
      (∀ U : CLeg M.dim → ℝ, (∀ y, |U y| ≤ R) → ∀ t, 0 < t → t ≤ t₀ →
        |rhsF fam h T l α κ t U - ∑ j : Fin 4, t ^ ((j : ℕ) + 1) * rhsC fam h T l α κ j U| ≤ C * t ^ 5) ∧
      ∀ (U U' : CLeg M.dim → ℝ) (δ : ℝ), 0 ≤ δ → (∀ y, |U y| ≤ R) → (∀ y, |U' y| ≤ R) → (∀ y, |U y - U' y| ≤ δ) →
        ∀ j, |rhsC fam h T l α κ j U - rhsC fam h T l α κ j U'| ≤ C * δ := by
  have hE := hasT_eC H.frame hσ l
  have hI := hasT_iC H hσ h l α
  have hJ := hasT_jC H hσ h l κ
  have hQ := hasT_quad (T := T) H.frame hσ l.J2
  obtain ⟨C₁, t₁, hC₁, ht₁, ht₁1, e1, b1, l1⟩ := tc_uniform hE hR
  obtain ⟨C₂, t₂, hC₂, ht₂, ht₂1, e2, b2, l2⟩ := tc_uniform hI hR
  obtain ⟨C₃, t₃, hC₃, ht₃, ht₃1, e3, b3, l3⟩ := tc_uniform hJ hR
  obtain ⟨C₄, t₄, hC₄, ht₄, ht₄1, e4, b4, _⟩ := tc_uniform hQ hR
  -- the coupling of the last list
  set a : ℝ := |α| + |κ| with ha
  have ha0 : 0 ≤ a := by positivity
  set t₀ : ℝ := min (min (min t₁ t₂) (min t₃ t₄)) (1 / (2 * (a + 1))) with ht₀
  have ht₀0 : 0 < t₀ := lt_min (lt_min (lt_min ht₁ ht₂) (lt_min ht₃ ht₄)) (by positivity)
  have ht₀1 : t₀ ≤ 1 := (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans ht₁1))
  refine ⟨C₁ + 3 * C₂ + 5 * C₃ + 2 * a * (6 * C₄), t₀, by positivity, ht₀0, ht₀1, fun U hU t ht htt => ?_,
    fun U U' δ hδ hU hU' hd j => ?_⟩
  · have ht1 : t ≤ 1 := htt.trans ht₀1
    have hUb : ∃ R : ℝ, ∀ y, |U y| ≤ R := ⟨R, hU⟩
    have E := e1 U hU t ht (htt.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
    have I := e2 U hU t ht (htt.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
    have J := e3 U hU t ht (htt.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have Q := e4 U hU t ht (htt.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    have hE0 := tc_eC_low H.frame hσ l hUb
    have hI0 := tc_const hI (iC_zero h l α) hUb
    have hJ0 := tc_const hJ (jC_zero h l κ) hUb
    have hQ0 := (tc_lead hQ (by norm_num) (leadQ_smul l.J2) (quadC_lead H.frame hσ l.J2) hUb).1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at E I J Q
    rw [hE0 0 (by norm_num), hE0 1 (by norm_num), hE0 2 (by norm_num)] at E
    rw [hI0] at I
    rw [hJ0] at J
    rw [hQ0 0 (by norm_num), hQ0 1 (by norm_num)] at Q
    simp only [mul_zero, add_zero, zero_add] at E I J Q
    have hQb := order_two_size ht ht1 hC₄ Q (b4 U hU 2 (by norm_num)) (b4 U hU 3 (by norm_num)) (b4 U hU 4 (by norm_num))
      (b4 U hU 5 (by norm_num)) (b4 U hU 6 (by norm_num))
    have hinv := inverse_coupling (α := α) (κ := κ) ht ht1
      ((le_div_iff₀ (by positivity)).mp (htt.trans (min_le_right _ _)))
    have p4 : |(((t ^ 2)⁻¹ + α + κ * t ^ 2)⁻¹ - t ^ 2) * evalQuad T l.J2 (fun _ => True) (cfgC T fun y => t * U y)| ≤
        2 * a * (6 * C₄) * t ^ 5 := by
      rw [abs_mul]
      calc _ ≤ (2 * a * t ^ 4) * (6 * C₄ * t ^ 2) := mul_le_mul hinv hQb (abs_nonneg _) (by positivity)
        _ = 2 * a * (6 * C₄) * t ^ 6 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht1 (by norm_num)) (by positivity)
    have hmain := collect_orders ht ht1 hC₂ hC₃ E I J (b2 U hU 5 (by norm_num)) (b2 U hU 6 (by norm_num))
      (b3 U hU 3 (by norm_num)) (b3 U hU 4 (by norm_num)) (b3 U hU 5 (by norm_num)) (b3 U hU 6 (by norm_num)) p4
    have hsplit : rhsF fam h T l α κ t U = (t ^ 2)⁻¹ * (eC T l fun y => t * U y) + (iC fam h T l α fun y => t * U y) +
        t ^ 2 * (jC fam h T l κ fun y => t * U y) +
          (((t ^ 2)⁻¹ + α + κ * t ^ 2)⁻¹ - t ^ 2) * evalQuad T l.J2 (fun _ => True) (cfgC T fun y => t * U y) := by
      unfold rhsF listsAt iC jC eC
      ring
    have hsum : ∑ j : Fin 4, t ^ ((j : ℕ) + 1) * rhsC fam h T l α κ j U =
        (t ^ 2)⁻¹ * (t ^ 3 * tc (eC T l) 3 U + t ^ 4 * tc (eC T l) 4 U + t ^ 5 * tc (eC T l) 5 U + t ^ 6 * tc (eC T l) 6 U) +
          (t ^ 1 * tc (iC fam h T l α) 1 U + t ^ 2 * tc (iC fam h T l α) 2 U + t ^ 3 * tc (iC fam h T l α) 3 U +
            t ^ 4 * tc (iC fam h T l α) 4 U) +
          t ^ 2 * (t ^ 1 * tc (jC fam h T l κ) 1 U + t ^ 2 * tc (jC fam h T l κ) 2 U) := by
      have c0 : rhsC fam h T l α κ 0 U = tc (eC T l) 3 U + tc (iC fam h T l α) 1 U := by
        unfold rhsC; simp
      have c1 : rhsC fam h T l α κ 1 U = tc (eC T l) 4 U + tc (iC fam h T l α) 2 U := by
        unfold rhsC
        have : tc (jC fam h T l κ) (((1 : Fin 4) : ℕ) - 1) U = 0 := hJ0
        rw [this]; simp
      have c2 : rhsC fam h T l α κ 2 U = tc (eC T l) 5 U + tc (iC fam h T l α) 3 U + tc (jC fam h T l κ) 1 U := rfl
      have c3 : rhsC fam h T l α κ 3 U = tc (eC T l) 6 U + tc (iC fam h T l α) 4 U + tc (jC fam h T l κ) 2 U := rfl
      rw [Fin.sum_univ_four, c0, c1, c2, c3]
      change t ^ 1 * _ + t ^ 2 * _ + t ^ 3 * _ + t ^ 4 * _ = _
      have ht2 : t ^ 2 ≠ 0 := (pow_pos ht 2).ne'
      field_simp
      ring
    rw [hsplit, hsum]
    exact hmain
  · have h1 := l1 U U' δ hδ hU hU' hd ((j : ℕ) + 3) (by omega)
    have h2 := l2 U U' δ hδ hU hU' hd ((j : ℕ) + 1) (by omega)
    have h3 := l3 U U' δ hδ hU hU' hd ((j : ℕ) - 1) (by omega)
    unfold rhsC
    have hge : (C₁ + C₂ + C₃) * δ ≤ (C₁ + 3 * C₂ + 5 * C₃ + 2 * a * (6 * C₄)) * δ :=
      mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg ha0 hC₄]) hδ
    refine le_trans ?_ hge
    split_ifs
    · rw [abs_le] at h1 h2 ⊢
      have := mul_nonneg hC₃ hδ
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · rw [abs_le] at h1 h2 h3 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end Rhs

end PCMMassGap
