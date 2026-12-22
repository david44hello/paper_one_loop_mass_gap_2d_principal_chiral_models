-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeReserveFine30B
import PCMMassGap.Proofs.SectionThreeStepTests30B
import Mathlib

/-!
# Section 3, the core reserve: the rows `N` and `Z`

`[SharpO4, (5.15), Appendix C.3]`. A single row `ζ · (1 - M* M) ζ / 2` need not be nonnegative. Its sum over
the rows near a component is nonnegative up to an exponentially small error, because `1 - M* M = N* N`,
`N X_{h+1} = 0`, and `ζ` differs from `X_{h+1} V` near the component only close to its output seeds.

* `gram_local_ge`: the abstract estimate for a localized Gram matrix.
* `zeta_eq_of_far`: the clipping and the masks are inactive away from the output seeds.
* `coarse_N_ge`: the assigned rows `N + Z`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

set_option linter.unusedSectionVars false

/-! ### 1. A localized Gram matrix -/

section Gram

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ}

/-- Action of a real matrix on a field of complex matrices. -/
noncomputable def actK (G : ι → ι → ℝ) (v : ι → Matrix (Fin n) (Fin n) ℂ) (e : ι) :
    Matrix (Fin n) (Fin n) ℂ := ∑ e', (G e e' : ℂ) • v e'

lemma actK_add (G : ι → ι → ℝ) (v w : ι → Matrix (Fin n) (Fin n) ℂ) (e : ι) :
    actK G (fun e => v e + w e) e = actK G v e + actK G w e := by
  unfold actK; simp only [smul_add, Finset.sum_add_distrib]

lemma fnorm_actK_le (G : ι → ι → ℝ) (v : ι → Matrix (Fin n) (Fin n) ℂ) (e : ι) :
    fnorm (actK G v e) ≤ ∑ e', |G e e'| * fnorm (v e') := fnorm_sum_smul_le _ _ _

lemma actK_adj {G : ι → ι → ℝ} (hG : ∀ e e', G e e' = G e' e) (v w : ι → Matrix (Fin n) (Fin n) ℂ) :
    ∑ e, frobInner (v e) (actK G w e) = ∑ e, frobInner (actK G v e) (w e) := by
  unfold actK
  simp only [frobInner_sum_right_t, frobInner_sum_left_t, frobInner_smul_right_t, frobInner_smul_left_t]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => by rw [hG]

/-- The Gram matrix of a finite family. -/
noncomputable def gramOf (N : κ → ι → ℝ) (e e' : ι) : ℝ := ∑ s, N s e * N s e'

lemma gramOf_comm (N : κ → ι → ℝ) (e e' : ι) : gramOf N e e' = gramOf N e' e :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma actK_gramOf (N : κ → ι → ℝ) (v : ι → Matrix (Fin n) (Fin n) ℂ) (e : ι) :
    actK (gramOf N) v e = ∑ s, (N s e : ℂ) • ∑ e', (N s e' : ℂ) • v e' := by
  rw [sum_smul_sum_smul]; rfl

lemma actK_gramOf_nonneg (N : κ → ι → ℝ) (v : ι → Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ ∑ e, frobInner (actK (gramOf N) v e) (v e) := by
  have h : ∑ e, frobInner (actK (gramOf N) v e) (v e) =
      ∑ s, frobInner (∑ e', (N s e' : ℂ) • v e') (∑ e', (N s e' : ℂ) • v e') := by
    simp_rw [actK_gramOf, frobInner_sum_left_t _ (v _), frobInner_smul_left_t]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [frobInner_sum_right_t]
    exact Finset.sum_congr rfl fun e _ => (frobInner_smul_right_t _ _ _).symm
  rw [h]
  exact Finset.sum_nonneg fun s _ => by rw [frobInner_self_eq]; positivity

/-- Local positivity of a Gram matrix `N* N`. The field `ζ` is close to a field `Xf` with `N Xf = 0`, except on
a set `A` well inside the region `S` and possibly far away from `S`. -/
theorem gram_local_ge (N : κ → ι → ℝ) (ζ Xs Xf : ι → Matrix (Fin n) (Fin n) ℂ) (S S₆ A : ι → Prop)
    {Z D u K η : ℝ} (hZ : 0 ≤ Z) (hD : 0 ≤ D) (hu : 0 ≤ u) (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hNX : ∀ s, ∑ e, (N s e : ℂ) • Xf e = 0) (hζ : ∀ e, fnorm (ζ e) ≤ Z)
    (hXs : ∀ e, fnorm (Xs e - Xf e) ≤ u) (hd : ∀ e, fnorm (ζ e - Xs e) ≤ D)
    (hrow : ∀ e, ∑ e', |gramOf N e e'| ≤ K) (hAS : ∀ e, A e → S e)
    (hA : ∀ e, S₆ e → ζ e ≠ Xs e → A e)
    (h₆ : ∀ e, S e → ∑ e', (if S₆ e' then 0 else |gramOf N e e'|) ≤ η)
    (h₅ : ∀ e, A e → ∑ e', (if S e' then 0 else |gramOf N e e'|) ≤ η) (hSS : ∀ e, S e → S₆ e) :
    -((∑ e, if S e then (1 : ℝ) else 0) * (Z * (K * u) + Z * (η * D) + Z * (η * D) + D * (η * D) +
      D * (K * u))) ≤ ∑ e, if S e then frobInner (ζ e) (actK (gramOf N) ζ e) else 0 := by
  set G := gramOf N with hG
  have hGs : ∀ e e', G e e' = G e' e := gramOf_comm N
  set d₁ : ι → Matrix (Fin n) (Fin n) ℂ := fun e => if S₆ e then ζ e - Xs e else 0 with hd1
  set d₂ : ι → Matrix (Fin n) (Fin n) ℂ := fun e => if S₆ e then 0 else ζ e - Xs e with hd2
  set u' : ι → Matrix (Fin n) (Fin n) ℂ := fun e => Xs e - Xf e with hu'
  set cS : ℝ := ∑ e, if S e then (1 : ℝ) else 0 with hcS
  have hXf : ∀ e, actK G Xf e = 0 := by
    intro e; rw [hG, actK_gramOf]; simp only [hNX, smul_zero, Finset.sum_const_zero]
  have hsplit : ∀ e, actK G ζ e = actK G d₁ e + actK G d₂ e + actK G u' e := by
    intro e
    have h1 : ζ = fun e => ((d₁ e + d₂ e) + u' e) + Xf e := by
      funext e; simp only [hd1, hd2, hu']; split_ifs <;> abel
    conv_lhs => rw [h1]
    rw [actK_add, actK_add, actK_add, hXf, add_zero]
  have hd1n : ∀ e, fnorm (d₁ e) ≤ if A e then D else 0 := by
    intro e
    simp only [hd1]
    by_cases h6 : S₆ e
    · rw [ite_eq_left h6]
      by_cases hAe : A e
      · rw [ite_eq_left hAe]; exact hd e
      · rw [ite_eq_right hAe]
        have : ζ e = Xs e := by by_contra hc; exact hAe (hA e h6 hc)
        rw [this, sub_self, fnorm_zero]
    · rw [ite_eq_right h6, fnorm_zero]; split_ifs; exacts [hD, le_rfl]
  have hAnn : ∀ e, 0 ≤ if A e then D else 0 := fun e => by split_ifs; exacts [hD, le_rfl]
  have hcA : ∑ e, (if A e then D else 0) ≤ cS * D := by
    rw [hcS, Finset.sum_mul]
    refine Finset.sum_le_sum fun e _ => ?_
    by_cases hAe : A e
    · rw [ite_eq_left hAe, ite_eq_left (hAS e hAe), one_mul]
    · rw [ite_eq_right hAe]; split_ifs <;> simp [hD]
  have hact2 : ∀ e, (∑ e', (if S₆ e' then 0 else |G e e'|) ≤ η) → fnorm (actK G d₂ e) ≤ η * D := by
    intro e he
    refine (fnorm_actK_le _ _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun e' _ => ?_)
      ((le_of_eq (Finset.sum_mul _ _ _).symm).trans (mul_le_mul_of_nonneg_right he hD))
    simp only [hd2]
    split_ifs with h
    · rw [fnorm_zero, mul_zero, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hd e') (abs_nonneg _)
  have hactu : ∀ e, fnorm (actK G u' e) ≤ K * u := by
    intro e
    refine (fnorm_actK_le _ _ _).trans ?_
    refine (Finset.sum_le_sum fun e' _ => mul_le_mul_of_nonneg_left (hXs e') (abs_nonneg _)).trans ?_
    rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hrow e) hu
  -- the region `S`
  have e1 : ∑ e, (if S e then frobInner (ζ e) (actK G ζ e) else 0) =
      (∑ e, frobInner (ζ e) (actK G d₁ e)) - (∑ e, if S e then 0 else frobInner (ζ e) (actK G d₁ e)) +
      (∑ e, if S e then frobInner (ζ e) (actK G d₂ e) else 0) +
      ∑ e, if S e then frobInner (ζ e) (actK G u' e) else 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs
    · rw [hsplit, frobInner_add_right_t, frobInner_add_right_t]; ring
    · ring
  have e2 : ∑ e, frobInner (ζ e) (actK G d₁ e) = (∑ e, frobInner (actK G d₁ e) (d₁ e)) +
      (∑ e, frobInner (d₁ e) (actK G d₂ e)) + ∑ e, frobInner (d₁ e) (actK G u' e) := by
    rw [actK_adj hGs, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hsplit, frobInner_comm_t _ (d₁ e), frobInner_add_right_t, frobInner_add_right_t,
      frobInner_comm_t (d₁ e) (actK G d₁ e)]
  have p1 : 0 ≤ ∑ e, frobInner (actK G d₁ e) (d₁ e) := actK_gramOf_nonneg N d₁
  have p2 : -(cS * (D * (η * D))) ≤ ∑ e, frobInner (d₁ e) (actK G d₂ e) := by
    have hb : ∑ e, (if A e then D else 0) * (η * D) ≤ cS * (D * (η * D)) := by
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right hcA (by positivity)).trans (le_of_eq (by ring))
    refine le_trans (neg_le_neg hb) ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    have h1 := (abs_le.mp (abs_frobInner_le (d₁ e) (actK G d₂ e))).1
    by_cases hAe : A e
    · have h2 := hact2 e (h₆ e (hAS e hAe))
      have h3 := mul_le_mul (hd1n e) h2 (fnorm_nonneg _) (hAnn e)
      linarith
    · have h2 := hd1n e
      rw [ite_eq_right hAe] at h2 ⊢
      have h3 : fnorm (d₁ e) = 0 := le_antisymm h2 (fnorm_nonneg _)
      rw [h3, zero_mul] at h1
      linarith
  have p3 : -(cS * (D * (K * u))) ≤ ∑ e, frobInner (d₁ e) (actK G u' e) := by
    have hb : ∑ e, (if A e then D else 0) * (K * u) ≤ cS * (D * (K * u)) := by
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right hcA (by positivity)).trans (le_of_eq (by ring))
    refine le_trans (neg_le_neg hb) ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    have h1 := (abs_le.mp (abs_frobInner_le (d₁ e) (actK G u' e))).1
    have h3 := mul_le_mul (hd1n e) (hactu e) (fnorm_nonneg _) (hAnn e)
    linarith
  have p4 : ∑ e, (if S e then 0 else frobInner (ζ e) (actK G d₁ e)) ≤ cS * (Z * (η * D)) := by
    calc ∑ e, (if S e then 0 else frobInner (ζ e) (actK G d₁ e))
        ≤ ∑ e, ∑ e', Z * ((if S e then 0 else |G e' e|) * (if A e' then D else 0)) := by
          refine Finset.sum_le_sum fun e _ => ?_
          split_ifs with hS
          · simp
          · refine (abs_le.mp (abs_frobInner_le _ _)).2.trans ?_
            rw [← Finset.mul_sum]
            refine mul_le_mul (hζ e) ((fnorm_actK_le _ _ _).trans (Finset.sum_le_sum fun e' _ => ?_))
              (fnorm_nonneg _) hZ
            rw [hGs e e']
            exact mul_le_mul_of_nonneg_left (hd1n e') (abs_nonneg _)
      _ = ∑ e', Z * ((∑ e, if S e then 0 else |G e' e|) * (if A e' then D else 0)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e' _ => ?_
          rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ ∑ e', Z * (η * (if A e' then D else 0)) := by
          refine Finset.sum_le_sum fun e' _ => mul_le_mul_of_nonneg_left ?_ hZ
          split_ifs with hA'
          · exact mul_le_mul_of_nonneg_right (h₅ e' hA') hD
          · simp
      _ ≤ cS * (Z * (η * D)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcA hη) hZ
          linarith
  have p5 : -(cS * (Z * (η * D))) ≤ ∑ e, if S e then frobInner (ζ e) (actK G d₂ e) else 0 := by
    rw [hcS, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    split_ifs with hS
    · have h1 := (abs_le.mp (abs_frobInner_le (ζ e) (actK G d₂ e))).1
      have h2 := mul_le_mul (hζ e) (hact2 e (h₆ e hS)) (fnorm_nonneg _) hZ
      linarith
    · simp
  have p6 : -(cS * (Z * (K * u))) ≤ ∑ e, if S e then frobInner (ζ e) (actK G u' e) else 0 := by
    rw [hcS, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    split_ifs with hS
    · have h1 := (abs_le.mp (abs_frobInner_le (ζ e) (actK G u' e))).1
      have h2 := mul_le_mul (hζ e) (hactu e) (fnorm_nonneg _) hZ
      linarith
    · simp
  rw [e1, e2]
  linarith

end Gram

/-! ### 2. The rows of a component -/

namespace StepModel

variable {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m]

/-- `ζ - M* M ζ` is `N* N ζ` up to the numerical truncation. -/
lemma gram_defect_le {r : ℝ} (hcut : ∀ d : ℝ, 𝒮.cut d ↔ d ≤ r)
    (ζ : CoarseRow m → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {Z : ℝ} (hZ : 0 ≤ Z)
    (hζ : ∀ E, fnorm (ζ E) ≤ Z) (g : Fin 8) (e : Fin 4 × TorusSite m) :
    fnorm ((ζ (g, e) - 𝒮.adjOf m (𝒮.nuOf m ζ) (𝒮.wOf m ζ) (g, e)) -
      actK (gramOf (𝒮.kerN m)) (fun e' => ζ (g, e')) e) ≤
      4 * opC 𝒮.fam ^ 2 * cutTail 𝒮.fam.m_op r L * Z := by
  have hCpos := opC_pos 𝒮.fam
  have hL0 : (0 : ℝ) < L := L_pos
  have hε := cutTail_pos 𝒮.fam.m_op r L
  set ε := cutTail 𝒮.fam.m_op r L
  -- the complete kernels
  have hfull : ζ (g, e) = (∑ f, (𝒮.full.kerMf m f e : ℂ) • ∑ e', (𝒮.full.kerMf m f e' : ℂ) • ζ (g, e')) +
      (∑ w, (𝒮.full.kerX' m e w : ℂ) • ∑ e', (𝒮.full.kerX' m e' w : ℂ) • ζ (g, e')) +
      actK (gramOf (𝒮.kerN m)) (fun e' => ζ (g, e')) e := by
    rw [actK_gramOf, sum_smul_sum_smul, sum_smul_sum_smul, sum_smul_sum_smul, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    simp_rw [← add_smul, ← Complex.ofReal_add, 𝒮.torus_completion m e]
    simp
  have hsplit : (ζ (g, e) - 𝒮.adjOf m (𝒮.nuOf m ζ) (𝒮.wOf m ζ) (g, e)) -
      actK (gramOf (𝒮.kerN m)) (fun e' => ζ (g, e')) e =
      -((∑ f, ((𝒮.kerMf m f e - 𝒮.full.kerMf m f e : ℝ) : ℂ) • 𝒮.nuOf m ζ (g, f)) +
        (∑ f, (𝒮.full.kerMf m f e : ℂ) • ∑ e', ((𝒮.kerMf m f e' - 𝒮.full.kerMf m f e' : ℝ) : ℂ) • ζ (g, e')) +
        (∑ w, ((𝒮.kerX' m e w - 𝒮.full.kerX' m e w : ℝ) : ℂ) • 𝒮.wOf m ζ (g, w)) +
        ∑ w, (𝒮.full.kerX' m e w : ℂ) • ∑ e', ((𝒮.kerX' m e' w - 𝒮.full.kerX' m e' w : ℝ) : ℂ) • ζ (g, e')) := by
    conv_lhs => rw [hfull]
    unfold adjOf nuOf wOf
    simp only [kerMc_eq, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib, smul_sub]
    abel
  rw [hsplit, fnorm_neg]
  have b1 : fnorm (∑ f, ((𝒮.kerMf m f e - 𝒮.full.kerMf m f e : ℝ) : ℂ) • 𝒮.nuOf m ζ (g, f)) ≤
      opC 𝒮.fam ^ 2 * ε * Z := by
    refine (fnorm_sum_smul_le _ _ _).trans ?_
    refine (Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (𝒮.fnorm_nuOf_le m ζ hζ hZ (g, f))
      (abs_nonneg _)).trans ?_
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right (𝒮.kerMf_col_tail m hcut e) (by positivity)).trans (le_of_eq ?_)
    change opC 𝒮.fam * L * ε * _ = _
    field_simp
  have b2 : fnorm (∑ f, (𝒮.full.kerMf m f e : ℂ) •
      ∑ e', ((𝒮.kerMf m f e' - 𝒮.full.kerMf m f e' : ℝ) : ℂ) • ζ (g, e')) ≤ opC 𝒮.fam ^ 2 * ε * Z := by
    have h1 : ∀ f, fnorm (∑ e', ((𝒮.kerMf m f e' - 𝒮.full.kerMf m f e' : ℝ) : ℂ) • ζ (g, e')) ≤
        opC 𝒮.fam / L * ε * Z := by
      intro f
      refine (fnorm_sum_smul_le _ _ _).trans ?_
      refine (Finset.sum_le_sum fun e' _ => mul_le_mul_of_nonneg_left (hζ (g, e')) (abs_nonneg _)).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (𝒮.kerMf_row_tail m hcut f) hZ
    refine (fnorm_sum_smul_le _ _ _).trans ?_
    refine (Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (h1 f) (abs_nonneg _)).trans ?_
    rw [← Finset.sum_mul]
    have h2 : ∑ f, |𝒮.full.kerMf m f e| ≤ opC 𝒮.fam * L := 𝒮.full.kerMf_col m e
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (le_of_eq ?_)
    field_simp
  have b3 : fnorm (∑ w, ((𝒮.kerX' m e w - 𝒮.full.kerX' m e w : ℝ) : ℂ) • 𝒮.wOf m ζ (g, w)) ≤
      opC 𝒮.fam ^ 2 * ε * Z := by
    refine (fnorm_sum_smul_le _ _ _).trans ?_
    refine (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (𝒮.fnorm_wOf_le m ζ hζ hZ (g, w))
      (abs_nonneg _)).trans ?_
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right (𝒮.kerX'_tail m hcut e) (by positivity)).trans (le_of_eq ?_)
    change opC 𝒮.fam * ε * _ = _
    ring
  have b4 : fnorm (∑ w, (𝒮.full.kerX' m e w : ℂ) •
      ∑ e', ((𝒮.kerX' m e' w - 𝒮.full.kerX' m e' w : ℝ) : ℂ) • ζ (g, e')) ≤ opC 𝒮.fam ^ 2 * ε * Z := by
    have h1 : ∀ w, fnorm (∑ e', ((𝒮.kerX' m e' w - 𝒮.full.kerX' m e' w : ℝ) : ℂ) • ζ (g, e')) ≤
        opC 𝒮.fam * ε * Z := by
      intro w
      refine (fnorm_sum_smul_le _ _ _).trans ?_
      refine (Finset.sum_le_sum fun e' _ => mul_le_mul_of_nonneg_left (hζ (g, e')) (abs_nonneg _)).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (𝒮.kerX'_col_tail m hcut w) hZ
    refine (fnorm_sum_smul_le _ _ _).trans ?_
    refine (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h1 w) (abs_nonneg _)).trans ?_
    rw [← Finset.sum_mul]
    have h2 : ∑ w, |𝒮.full.kerX' m e w| ≤ opC 𝒮.fam := 𝒮.full.kerX'_row m e
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (le_of_eq (by ring))
  refine (fnorm_add_le _ _).trans ?_
  refine (add_le_add (fnorm_add_le _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add (fnorm_add_le _ _) le_rfl) le_rfl).trans ?_
  linarith

end StepModel

namespace ReserveCtx

variable {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} {𝒮 : StepModel M L σ} {m : ℕ} [NeZero m]
  {W t τ R r : ℝ} {V : TorusConfig M m} {q : TorusConfig M (m * L)} {tag : TorusSite m → Fin L × Fin L}
  {Cp : Finset (Seed m L)} (C : ReserveCtx 𝒮 m W t τ R r V q tag Cp)

include C

/-- An output bond near the component with a chord above the threshold is close to the component. -/
lemma nearB_of_long_out {Y : TorusSite m} (hY : NearB Cp (6 * R) Y) {b : TorusBond m}
    (hd : L * torusL1Dist m Y b.1 ≤ R / 100) (hb : τ < torusBondChord M m V b) : NearB Cp R Y := by
  have hR := C.R_ge
  have hLR := C.L_le
  have h1 : torusL1Dist (m * L) (blockCorner m L Y) (blockCorner m L b.1) ≤ R / 100 :=
    (torusL1Dist_corner_corner _ _).trans hd
  have h2 : NearC Cp (13 * R) (blockCorner m L b.1) :=
    (hY.corner (ρ' := 6 * R + 2 * L) le_rfl).step h1 (by linarith)
  have hmem := C.long_out_mem ((h2.nearB').mono (by linarith)) hb
  have h3 : NearC Cp 0 (blockCorner m L b.1) := nearC_of_mem hmem
    (by simp only [seedSites, Finset.mem_union]; exact Or.inl (corner_mem_blockSites b.1)) le_rfl
  rw [torusL1Dist_symm] at h1
  exact (h3.step h1 (by linarith)).nearB'

/-- Away from the output seeds the clipping and the masks are inactive. -/
lemma zeta_eq_of_far {E : CoarseRow m} (h6 : NearB Cp (6 * R) (coarseTurn m E.1 E.2.2))
    (hfar : ¬NearB Cp R (coarseTurn m E.1 E.2.2)) :
    𝒮.zeta m τ V E = 𝒮.coarseStack m V E ∧ (¬(E.2.1 : ℕ) < 2 → 𝒮.coarseMask m τ V E) := by
  have hR := C.R_ge
  have hLR := C.L_le
  have hL0 : (0 : ℝ) < L := StepModel.L_pos
  have hτ := C.tau_pos
  have ht := C.t_pos
  obtain ⟨g, i, Z⟩ := E
  have hstep : ∀ b : TorusBond m, torusL1Dist m Z b.1 ≤ R / (1000 * L) + 1 →
      τ < torusBondChord M m V (cBond m g b) → False := by
    intro b hb hlong
    refine hfar (C.nearB_of_long_out h6 (b := cBond m g b) ?_ hlong)
    have h1 := cBond_dist g b
    have h2 := torusL1Dist_tri m (coarseTurn m g Z) (coarseTurn m g b.1) (cBond m g b).1
    rw [torusL1Dist_coarseTurn] at h2
    have h3 : torusL1Dist m (coarseTurn m g Z) (cBond m g b).1 ≤ R / (1000 * L) + 2 := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hL0.le
    have h5 : (L : ℝ) * (R / (1000 * L) + 2) = R / 1000 + 2 * L := by field_simp
    simp only
    linarith
  by_cases hi : (i : ℕ) < 2
  · have hi2 : i = dirIdx (decide (i = 1)) := by
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> decide
    refine ⟨?_, fun h => absurd hi h⟩
    have hle : 𝒮.rowChord (𝒮.coarseStack m V (g, i, Z)) ≤ τ := by
      by_contra hc
      rw [hi2] at hc
      have h : 𝒮.rowChord (𝒮.coarseStack m V (g, dirIdx (decide (i = 1)), Z)) =
          torusBondChord M m V (cBond m g (Z, decide (i = 1))) := by
        have h : ∀ b : Bool, 𝒮.rowChord (𝒮.coarseStack m V (g, ⟨(dirFin b).1, by omega⟩, Z)) =
            torusBondChord M m (fun y => V (coarseTurn m g y)) (Z, b) := by
          intro b
          rw [𝒮.coarseStack_direct m C.cut_L V g (dirFin b) Z, 𝒮.rowChord_direct, torusBondChord_eq,
            axisStep_eq, chordDist_symm_def]
          cases b <;> rfl
        rw [cBond_chord, ← h]
        cases decide (i = 1) <;> rfl
      rw [h] at hc
      refine hstep (Z, decide (i = 1)) ?_ (not_le.mp hc)
      rw [torusL1Dist_self]; positivity
    unfold StepModel.zeta
    simp only [hi, ite_true, hle]
  · have hmask : 𝒮.coarseMask m τ V (g, i, Z) := by
      by_contra hc
      unfold StepModel.coarseMask printedBondMask at hc
      simp only [decide_eq_true_eq, not_forall, not_le] at hc
      obtain ⟨f, hf⟩ := hc
      have h1 := C.mask_witness_near (by linarith [C.tau_ge] : t / 2 ≤ τ) _ hf
      have h2 := torusL1Dist_le_symmBondDist m (Z, decide (i = 3)) f
      refine hstep f ?_ ?_
      · simp only at h2; linarith
      · rw [cBond_chord]
        refine lt_of_le_of_lt (le_mul_of_one_le_right hτ.le (Real.one_le_exp ?_)) hf
        have : 0 < maskLen 𝒮.fam := by unfold maskLen; have := 𝒮.fam.hm_op; positivity
        positivity
    refine ⟨?_, fun _ => hmask⟩
    unfold StepModel.zeta
    simp only [hi, ite_false, hmask, ite_true]

/-- Crude size of all rows, used in front of exponentially small factors. -/
noncomputable def _root_.PCMMassGap.crudeB (c : ℝ) (N : ℕ) : ℝ := 9 * c + c * Real.sqrt N

/-- Rows of `N* N` at a distance of order `R` are exponentially small. -/
lemma gramN_far (e : Fin 4 × TorusSite m) (T : Fin 4 × TorusSite m → Prop)
    (hT : ∀ e', ¬T e' → R / 1000 ≤ L * torusL1Dist m e.2 e'.2) :
    ∑ e', (if T e' then 0 else |gramOf (𝒮.kerN m) e e'|) ≤ opC 𝒮.fam ^ 2 * cutTail 𝒮.fam.m_op r L := by
  have hL0 : (0 : ℝ) < L := StepModel.L_pos
  have hμ := 𝒮.fam.hm_op
  have h1 := 𝒮.gramN_weight m e
  calc _ ≤ ∑ e', (|𝒮.gramN m e e'| * Real.exp (𝒮.fam.m_op * torusL1Dist m e.2 e'.2)) *
        cutTail 𝒮.fam.m_op r L := by
        refine Finset.sum_le_sum fun e' _ => ?_
        split_ifs with h
        · have := cutTail_pos 𝒮.fam.m_op r L; positivity
        · unfold cutTail
          rw [mul_assoc, ← Real.exp_add]
          refine le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp ?_)
          have h2 : r / L ≤ torusL1Dist m e.2 e'.2 := by
            rw [div_le_iff₀ hL0, mul_comm]
            linarith [hT e' h, C.r_le]
          have := mul_le_mul_of_nonneg_left h2 hμ.le
          linarith
    _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right h1 (cutTail_pos _ _ _).le

/-- The assigned rows `N + Z`. -/
theorem coarse_N_ge :
    -(32 * (Cp.card * (2 * (5 * R) + 6 * L + 1) ^ 2) * (5 * crudeB (opC 𝒮.fam) M.repDim ^ 2 *
      opC 𝒮.fam ^ 2 * cutTail 𝒮.fam.m_op r L)) ≤
      ∑ E : CoarseRow m, if NearB Cp (5 * R) (coarseTurn m E.1 E.2.2) then 𝒮.rowN m τ V E else 0 := by
  have hR := C.R_ge
  have hLR := C.L_le
  have hL0 : (0 : ℝ) < L := StepModel.L_pos
  have ht := C.t_pos
  have hCpos := opC_pos 𝒮.fam
  have hε := cutTail_pos 𝒮.fam.m_op r L
  set ε := cutTail 𝒮.fam.m_op r L with hεdef
  set c := opC 𝒮.fam with hc
  set sN := Real.sqrt (M.repDim : ℝ) with hsN
  have hsN0 : 0 ≤ sN := Real.sqrt_nonneg _
  set B := crudeB c M.repDim with hB
  have hBdef : B = 9 * c + c * sN := rfl
  have hB0 : 0 ≤ B := by rw [hBdef]; positivity
  set ζ := 𝒮.zeta m τ V with hζdef
  have hζ : ∀ E, fnorm (ζ E) ≤ 9 * c := fun E =>
    (C.zeta_le E).trans (mul_le_of_le_one_right (by positivity) C.t_le_one)
  have hdist : ∀ (g : Fin 8) (Y Z : TorusSite m) (a b : ℝ), NearB Cp a (coarseTurn m g Y) →
      ¬NearB Cp b (coarseTurn m g Z) → a + R / 100 ≤ b → R / 1000 ≤ L * torusL1Dist m Y Z := by
    intro g Y Z a b hY hZ hab
    by_contra hcon
    refine hZ ?_
    have h1 : torusL1Dist (m * L) (blockCorner m L (coarseTurn m g Y)) (blockCorner m L (coarseTurn m g Z)) ≤
        R / 1000 := by
      refine (torusL1Dist_corner_corner _ _).trans ?_
      rw [torusL1Dist_coarseTurn]; exact (not_le.mp hcon).le
    exact ((hY.corner (ρ' := a + 2 * L) le_rfl).step h1 (by linarith)).nearB'
  -- one turn
  have hturn : ∀ g : Fin 8, -((∑ e : Fin 4 × TorusSite m,
        if NearB Cp (5 * R) (coarseTurn m g e.2) then (1 : ℝ) else 0) * (5 * B ^ 2 * c ^ 2 * ε)) ≤
      ∑ e : Fin 4 × TorusSite m, if NearB Cp (5 * R) (coarseTurn m g e.2) then
        frobInner (ζ (g, e)) (actK (gramOf (𝒮.kerN m)) (fun e' => ζ (g, e')) e) else 0 := by
    intro g
    have hmain := gram_local_ge (𝒮.kerN m) (fun e => ζ (g, e)) (fun e => 𝒮.coarseStack m V (g, e))
      (fun e => 𝒮.full.coarseStack m V (g, e)) (fun e => NearB Cp (5 * R) (coarseTurn m g e.2))
      (fun e => NearB Cp (6 * R) (coarseTurn m g e.2)) (fun e => NearB Cp R (coarseTurn m g e.2))
      (Z := 9 * c) (D := B) (u := c * (ε * sN)) (K := c ^ 2) (η := c ^ 2 * ε)
      (by positivity) hB0 (by positivity) (by positivity) (by positivity)
      (fun s => by
        have h1 : ∀ e, (𝒮.kerN m s e : ℂ) • 𝒮.full.coarseStack m V (g, e) =
            ((StepModel.rowWeight : ℝ) : ℂ) • ((𝒮.kerN m s e : ℂ) •
              ∑ Z : TorusSite m, (𝒮.full.kerX' m e Z : ℂ) • M.ρ (V (coarseTurn m g Z))) := by
          intro e; unfold StepModel.coarseStack; rw [smul_comm]
        simp_rw [h1, ← Finset.smul_sum, sum_smul_sum_smul, 𝒮.torus_NX m s]
        simp)
      (fun e => hζ (g, e)) (fun e => 𝒮.coarseStack_tail m C.cut V (g, e))
      (fun e => (fnorm_sub_le _ _).trans (add_le_add (hζ (g, e)) (𝒮.fnorm_coarseStack_le m V (g, e))))
      (fun e => (Finset.sum_le_sum fun e' _ => le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp
        (mul_nonneg 𝒮.fam.hm_op.le (torusL1Dist_nonneg m e.2 e'.2)))).trans (𝒮.gramN_weight m e))
      (fun e he => he.mono (by linarith))
      (fun e h6 hne => by
        by_contra hfar
        exact hne (C.zeta_eq_of_far (E := (g, e)) h6 hfar).1)
      (fun e he => C.gramN_far e _ fun e' he' => hdist g e.2 e'.2 _ _ he he' (by linarith))
      (fun e he => C.gramN_far e _ fun e' he' => hdist g e.2 e'.2 _ _ he he' (by linarith))
      (fun e he => he.mono (by linarith))
    refine le_trans (neg_le_neg (mul_le_mul_of_nonneg_left ?_
      (Finset.sum_nonneg fun e _ => by split_ifs <;> norm_num))) hmain
    have h9 : 9 * c ≤ B := by rw [hBdef]; linarith [mul_nonneg hCpos.le hsN0]
    have hcs : c * sN ≤ B := by rw [hBdef]; linarith
    have k1 : 9 * c * (c ^ 2 * (c * (ε * sN))) ≤ B * (c ^ 2 * ε * B) := by
      calc _ = 9 * c * (c ^ 2 * ε * (c * sN)) := by ring
        _ ≤ _ := by gcongr
    have k2 : 9 * c * (c ^ 2 * ε * B) ≤ B * (c ^ 2 * ε * B) := by gcongr
    have k3 : B * (c ^ 2 * (c * (ε * sN))) ≤ B * (c ^ 2 * ε * B) := by
      calc _ = B * (c ^ 2 * ε * (c * sN)) := by ring
        _ ≤ _ := by gcongr
    calc _ ≤ B * (c ^ 2 * ε * B) + B * (c ^ 2 * ε * B) + B * (c ^ 2 * ε * B) + B * (c ^ 2 * ε * B) +
          B * (c ^ 2 * ε * B) := by linarith
      _ = _ := by ring
  -- the numerical truncation
  have hrow : ∀ E : CoarseRow m, (if NearB Cp (5 * R) (coarseTurn m E.1 E.2.2) then
        frobInner (ζ E) (actK (gramOf (𝒮.kerN m)) (fun e' => ζ (E.1, e')) E.2) / 2 else 0) -
      (if NearB Cp (5 * R) (coarseTurn m E.1 E.2.2) then 2 * B ^ 2 * c ^ 2 * ε else 0) ≤
      if NearB Cp (5 * R) (coarseTurn m E.1 E.2.2) then 𝒮.rowN m τ V E else 0 := by
    intro E
    split_ifs with hE
    · obtain ⟨g, e⟩ := E
      have h1 := 𝒮.gram_defect_le m C.cut ζ (Z := 9 * c) (by positivity) hζ g e
      set Q := (ζ (g, e) - 𝒮.adjOf m (𝒮.nuOf m ζ) (𝒮.wOf m ζ) (g, e)) with hQ
      set A := actK (gramOf (𝒮.kerN m)) (fun e' => ζ (g, e')) e with hAdef
      have h2 : 𝒮.rowN m τ V (g, e) = frobInner (ζ (g, e)) Q / 2 := rfl
      have h3 : frobInner (ζ (g, e)) Q = frobInner (ζ (g, e)) A + frobInner (ζ (g, e)) (Q - A) := by
        rw [← frobInner_add_right_t]; congr 1; abel
      have h4 := (abs_le.mp (abs_frobInner_le (ζ (g, e)) (Q - A))).1
      have h5 := mul_le_mul (hζ (g, e)) h1 (fnorm_nonneg _) (by positivity)
      have h9 : 9 * c ≤ B := by rw [hBdef]; linarith [mul_nonneg hCpos.le hsN0]
      have h6 : 9 * c * (4 * c ^ 2 * ε * (9 * c)) ≤ 4 * B ^ 2 * c ^ 2 * ε := by
        have h7 : (9 * c) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (by positivity) h9 2
        calc _ = 4 * c ^ 2 * ε * (9 * c) ^ 2 := by ring
          _ ≤ 4 * c ^ 2 * ε * B ^ 2 := by gcongr
          _ = _ := by ring
      rw [h2, h3]
      linarith
    · simp
  refine le_trans ?_ (Finset.sum_le_sum fun E _ => hrow E)
  rw [Finset.sum_sub_distrib]
  have hcount := card_coarseRow_near_le (Cp := Cp) (by linarith : (0 : ℝ) ≤ 5 * R)
  have hcnt : ∑ E : CoarseRow m, (if NearB Cp (5 * R) (coarseTurn m E.1 E.2.2) then (1 : ℝ) else 0) ≤
      32 * (Cp.card * (2 * (5 * R) + 6 * L + 1) ^ 2) := by
    refine (sum_ite_const_any (fun E : CoarseRow m => NearB Cp (5 * R) (coarseTurn m E.1 E.2.2))
      (i₁ := fun _ => Classical.propDecidable _) _).trans_le ?_
    rw [one_mul]; convert hcount
  have hsum1 : -(∑ E : CoarseRow m, (if NearB Cp (5 * R) (coarseTurn m E.1 E.2.2) then (1 : ℝ) else 0)) *
      (5 * B ^ 2 * c ^ 2 * ε) ≤ 2 * ∑ E : CoarseRow m, (if NearB Cp (5 * R) (coarseTurn m E.1 E.2.2) then
        frobInner (ζ E) (actK (gramOf (𝒮.kerN m)) (fun e' => ζ (E.1, e')) E.2) / 2 else 0) := by
    rw [Finset.mul_sum, Fintype.sum_prod_type, Fintype.sum_prod_type, neg_mul, Finset.sum_mul,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun g _ => (hturn g).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only
    split_ifs <;> ring
  have hsum2 : ∑ E : CoarseRow m, (if NearB Cp (5 * R) (coarseTurn m E.1 E.2.2) then 2 * B ^ 2 * c ^ 2 * ε else 0) =
      (∑ E : CoarseRow m, (if NearB Cp (5 * R) (coarseTurn m E.1 E.2.2) then (1 : ℝ) else 0)) *
        (2 * B ^ 2 * c ^ 2 * ε) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun E _ => by split_ifs <;> ring
  rw [hsum2]
  have hpos : 0 ≤ B ^ 2 * c ^ 2 * ε := by positivity
  have h1 := mul_le_mul_of_nonneg_right hcnt (by positivity : 0 ≤ 5 * B ^ 2 * c ^ 2 * ε)
  have h2 : 0 ≤ ∑ E : CoarseRow m, (if NearB Cp (5 * R) (coarseTurn m E.1 E.2.2) then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  linarith [mul_nonneg h2 hpos]

end ReserveCtx

end PCMMassGap
