-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitRhs30B
import Mathlib

/-!
# Section 3, the canonical orbit: the canonical step from an identity on `ℤ²`

If the coefficients of the anchored logarithm equal constants plus the coefficients of the right side at all bounded fields that vanish at
the anchor, then this holds at all bounded fields, and the canonical step holds on every torus.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

section StepRed

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ : ℝ}

/-- Lists at two configurations that differ by fixed factors. -/
lemma listsAt_two_sided (hT : IsLieFrame M T) (hσ : 0 ≤ σ) {l : CanonLists M σ} (hl : l.IsInvariant T) (b : ℝ) {u w : M.G}
    {q q' : LatticeSite → M.G} (hq : ∀ y, M.ρ (q' y) = M.ρ u * M.ρ (q y) * M.ρ w) :
    listsAt T l b (fun _ => True) q' = listsAt T l b (fun _ => True) q := by
  obtain ⟨h4, h5, h3, h6, h4'⟩ := hl
  unfold listsAt
  rw [tsEvalColor hT hσ h4 hq, tsEvalQuad hT _ hq, tsEvalColor hT hσ h5 hq, tsEvalColor hT hσ h3 hq,
    tsEvalColor hT hσ h6 hq, tsEvalColor hT hσ h4' hq, tsEvalQuad hT _ hq]

/-- The right side does not change under right translations. -/
lemma rhsF_translate (w : RelLog T) (hT : IsLieFrame M T) (hσ : 0 ≤ σ) (h : ℕ) {l : CanonLists M σ}
    (hl : l.IsInvariant T) (α κ : ℝ) {R : ℝ} {U : CLeg M.dim → ℝ} (hU : ∀ y, |U y| ≤ R) {t : ℝ} (ht : 0 < t)
    (htw : t * R ≤ w.r) : rhsF fam h T l α κ t (Zc w U t) = rhsF fam h T l α κ t U := by
  have h1 : ∀ z, expMat T (fun a => t * Zc w U t (z, a)) = M.ρ 1 * expMat T (fun a => t * U (z, a)) *
      M.ρ (expG M T fun a => t * U ((0, 0), a))⁻¹ := fun z => by
    have h3 := zc_exp w (x := fun a => U (z, a)) (y := fun a => U ((0, 0), a)) (fun a => hU (z, a))
      (fun a => hU ((0, 0), a)) ht htw
    have h4 : M.ρ (expG M T fun a => t * U ((0, 0), a)) = expMat T fun a => t * U ((0, 0), a) := hT.rho_expG_eq _
    rw [map_one, Matrix.one_mul, rho_inv_oc, h4]
    exact h3
  have h2 : ∀ z, M.ρ (cfgC T (fun y => t * Zc w U t y) z) = M.ρ 1 * M.ρ (cfgC T (fun y => t * U y) z) *
      M.ρ (expG M T fun a => t * U ((0, 0), a))⁻¹ := fun z => by
    have h3 : M.ρ (cfgC T (fun y => t * Zc w U t y) z) = expMat T fun a => t * Zc w U t (z, a) := hT.rho_expG_eq _
    have h4 : M.ρ (cfgC T (fun y => t * U y) z) = expMat T fun a => t * U (z, a) := hT.rho_expG_eq _
    rw [h3, h4]
    exact h1 z
  have e1 : orbKin fam h T (fun y => t * Zc w U t y) = orbKin fam h T fun y => t * U y := kinC_two_sided hT h h1
  have e2 : listsAt T l ((t ^ 2)⁻¹ + α + κ * t ^ 2) (fun _ => True) (cfgC T fun y => t * Zc w U t y) =
      listsAt T l ((t ^ 2)⁻¹ + α + κ * t ^ 2) (fun _ => True) (cfgC T fun y => t * U y) :=
    listsAt_two_sided hT hσ hl _ h2
  unfold rhsF
  rw [e1, e2]

/-- The coefficients of the right side along the curve. -/
lemma rhsC_curve (w : RelLog T) (H : StepCtx M T L fam spec τ) (hσ : 0 ≤ σ) (h : ℕ) {l : CanonLists M σ}
    (hl : l.IsInvariant T) (α κ : ℝ) {U : CLeg M.dim → ℝ} (hU : ∃ R : ℝ, ∀ y, |U y| ≤ R) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ t, 0 < t → t ≤ t₀ →
      |∑ j : Fin 4, t ^ ((j : ℕ) + 1) * (rhsC fam h T l α κ j U - rhsC fam h T l α κ j (Jc w U t))| ≤ C * t ^ 5 := by
  obtain ⟨R₁, hR₁⟩ := hU
  set R : ℝ := |R₁| + 1 with hR
  have hR1 : 1 ≤ R := by rw [hR]; linarith [abs_nonneg R₁]
  have hR0 : 0 < R := by linarith
  have hUR : ∀ y, |U y| ≤ R := fun y => (hR₁ y).trans (by rw [hR]; linarith [le_abs_self R₁])
  have hwB := w.B_nonneg
  set Rb : ℝ := R + 6 * (w.B * R ^ 6 * (1 + 1) ^ 6) + w.B * R ^ 7 with hRb
  have hRb1 : 0 ≤ 6 * (w.B * R ^ 6 * (1 + 1) ^ 6) := by positivity
  have hRb2 : 0 ≤ w.B * R ^ 7 := by positivity
  obtain ⟨C, t₁, hC, ht₁, ht₁1, hexp, hlip⟩ := rhsF_expansion H hσ h l α κ (R := Rb) (by linarith)
  refine ⟨2 * C + 4 * (C * (w.B * R ^ 7)), min t₁ (w.r / R), lt_min ht₁ (div_pos w.r_pos hR0),
    (min_le_left _ _).trans ht₁1, fun t ht htt => ?_⟩
  have ht1 : t ≤ 1 := htt.trans ((min_le_left _ _).trans ht₁1)
  have hw1 : t * R ≤ w.r := (le_div_iff₀ hR0).mp (htt.trans (min_le_right _ _))
  have hZJ : ∀ y, |Zc w U t y - Jc w U t y| ≤ w.B * R ^ 7 * t ^ 6 := fun y =>
    zc_sub_jc w hR1 (fun a => hUR _) (fun a => hUR _) ht hw1 y.2
  have hJ1 : ∀ y, |Jc w U t y| ≤ 6 * (w.B * R ^ 6 * (1 + 1) ^ 6) := fun y => by
    refine (jc_le w hR1 (fun a => hUR _) (fun a => hUR _) t y.2).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by norm_num))
    rw [abs_of_pos ht]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 6
  have hJR : ∀ y, |Jc w U t y| ≤ Rb := fun y => (hJ1 y).trans (by linarith)
  have hZR : ∀ y, |Zc w U t y| ≤ Rb := fun y => by
    have e1 : Zc w U t y = (Zc w U t y - Jc w U t y) + Jc w U t y := by ring
    rw [e1]
    have e2 : w.B * R ^ 7 * t ^ 6 ≤ w.B * R ^ 7 := mul_le_of_le_one_right hRb2 (pow_le_one₀ ht.le ht1)
    exact (abs_add_le _ _).trans ((add_le_add ((hZJ y).trans e2) (hJ1 y)).trans (by linarith))
  have hURb : ∀ y, |U y| ≤ Rb := fun y => (hUR y).trans (by linarith)
  have d1 := hexp U hURb t ht (htt.trans (min_le_left _ _))
  have d2 := hexp (Zc w U t) hZR t ht (htt.trans (min_le_left _ _))
  rw [rhsF_translate w H.frame hσ h hl α κ hUR ht hw1] at d2
  have d3 := fun j => hlip (Zc w U t) (Jc w U t) (w.B * R ^ 7 * t ^ 6) (by positivity) hZR hJR hZJ j
  have d5 : |∑ j : Fin 4, t ^ ((j : ℕ) + 1) * (rhsC fam h T l α κ j (Zc w U t) - rhsC fam h T l α κ j (Jc w U t))| ≤
      4 * (C * (w.B * R ^ 7)) * t ^ 5 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _j : Fin 4, C * (w.B * R ^ 7) * t ^ 5 := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, abs_of_nonneg (pow_nonneg ht.le _)]
          have h1 : t ^ ((j : ℕ) + 1) * t ^ 6 ≤ t ^ 5 := by
            rw [← pow_add]; exact pow_le_pow_of_le_one ht.le ht1 (by omega)
          calc _ ≤ t ^ ((j : ℕ) + 1) * (C * (w.B * R ^ 7 * t ^ 6)) := mul_le_mul_of_nonneg_left (d3 j) (pow_nonneg ht.le _)
            _ = C * (w.B * R ^ 7) * (t ^ ((j : ℕ) + 1) * t ^ 6) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by simp; ring
  have hsplit : ∑ j : Fin 4, t ^ ((j : ℕ) + 1) * (rhsC fam h T l α κ j U - rhsC fam h T l α κ j (Jc w U t)) =
      ((rhsF fam h T l α κ t U - ∑ j : Fin 4, t ^ ((j : ℕ) + 1) * rhsC fam h T l α κ j (Zc w U t)) -
        (rhsF fam h T l α κ t U - ∑ j : Fin 4, t ^ ((j : ℕ) + 1) * rhsC fam h T l α κ j U)) +
      ∑ j : Fin 4, t ^ ((j : ℕ) + 1) * (rhsC fam h T l α κ j (Zc w U t) - rhsC fam h T l α κ j (Jc w U t)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  rw [hsplit]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add d2 d1)) d5).trans (le_of_eq (by ring)))

lemma sum_Icc_eq (f : ℕ → ℝ) : ∑ k ∈ Finset.Icc 1 4, f k = ∑ j : Fin 4, f ((j : ℕ) + 1) := by
  rw [Fin.sum_univ_four, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  change f 1 + (f 2 + (f 3 + f 4)) = f 1 + f 2 + f 3 + f 4
  ring

/-- **The identity at all bounded fields.** -/
theorem identity_all (w : RelLog T) (H : TorCtx M T L fam spec τ) (hσ : 7 * τ ≤ σ * L) (h : ℕ) {l l' : CanonLists M σ}
    (hl : l.IsInvariant T) (hl' : l'.IsInvariant T) (α κ : ℝ) (scal : Fin 4 → ℝ)
    (hid : ∀ U : CLeg M.dim → ℝ, (∃ R : ℝ, ∀ y, |U y| ≤ R) → (∀ a, U ((0, 0), a) = 0) → ∀ j : Fin 4,
      Pk T fam spec τ h l ((j : ℕ) + 1) U = scal j + rhsC fam h T l' α κ j U)
    {U : CLeg M.dim → ℝ} (hU : ∃ R : ℝ, ∀ y, |U y| ≤ R) (j : Fin 4) :
    Pk T fam spec τ h l ((j : ℕ) + 1) U = scal j + rhsC fam h T l' α κ j U := by
  have hσ0 := sigma_nonneg_of H.toStepCtx hσ
  obtain ⟨C₁, h1⟩ := powSpan_order (pk_curve w H hσ h hl hU)
  obtain ⟨C₂, t₀, ht₀, ht₀1, h2⟩ := rhsC_curve w H.toStepCtx hσ0 h hl' α κ hU
  -- the curve is bounded and vanishes at the anchor
  have hJ : ∀ t, ∃ R : ℝ, ∀ y, |Jc w U t y| ≤ R := fun t => by
    obtain ⟨R, hR⟩ := hU
    have hR1 : 1 ≤ |R| + 1 := by linarith [abs_nonneg R]
    exact ⟨_, fun y => jc_le w hR1 (fun a => (hR _).trans (by linarith [le_abs_self R]))
      (fun a => (hR _).trans (by linarith [le_abs_self R])) t y.2⟩
  set c : ℕ → ℝ := fun i => if hi : 1 ≤ i ∧ i ≤ 4 then
    Pk T fam spec τ h l i U - scal ⟨i - 1, by omega⟩ - rhsC fam h T l' α κ ⟨i - 1, by omega⟩ U else 0 with hc
  have hcj : ∀ j : Fin 4, c ((j : ℕ) + 1) =
      Pk T fam spec τ h l ((j : ℕ) + 1) U - scal j - rhsC fam h T l' α κ j U := fun j => by
    simp only [hc]
    rw [dite_eq_left (show 1 ≤ (j : ℕ) + 1 ∧ (j : ℕ) + 1 ≤ 4 from ⟨by omega, by omega⟩)]
    rfl
  have h3 := coeffs_zero_of_order (J := 4) (k := 5) c ht₀ (C := C₁ + C₂) fun t ht htt => by
    have e1 := h1 t ht (htt.trans ht₀1)
    have e2 := h2 t ht htt
    rw [sum_Icc_eq fun k => t ^ k * (Pk T fam spec τ h l k U - Pk T fam spec τ h l k (Jc w U t))] at e1
    have e3 : ∑ i ∈ Finset.range (4 + 1), t ^ i * c i =
        (∑ j : Fin 4, t ^ ((j : ℕ) + 1) * (Pk T fam spec τ h l ((j : ℕ) + 1) U -
          Pk T fam spec τ h l ((j : ℕ) + 1) (Jc w U t))) -
        ∑ j : Fin 4, t ^ ((j : ℕ) + 1) * (rhsC fam h T l' α κ j U - rhsC fam h T l' α κ j (Jc w U t)) := by
      rw [Finset.sum_range_succ', Finset.sum_range, ← Finset.sum_sub_distrib]
      have : c 0 = 0 := by simp [hc]
      rw [this, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hcj, hid (Jc w U t) (hJ t) (Jc_anchor w U t) j]; ring
    rw [e3]
    exact (abs_sub _ _).trans ((add_le_add e1 e2).trans (le_of_eq (by ring)))
  have h4 := h3 ((j : ℕ) + 1) (by omega) (by omega)
  rw [hcj] at h4
  linarith

open StepModel in
/-- **The canonical step from the identity at fields that vanish at the anchor.** -/
theorem canonicalStep_of_identity (H : TorCtx M T L fam spec τ) (hσ : 7 * τ ≤ σ * L) (h : ℕ) {l l' : CanonLists M σ}
    (hl : l.IsInvariant T) (hl' : l'.IsInvariant T) (α κ : ℝ) (scal : Fin 4 → ℝ)
    (hid : ∀ U : CLeg M.dim → ℝ, (∃ R : ℝ, ∀ y, |U y| ≤ R) → (∀ a, U ((0, 0), a) = 0) → ∀ j : Fin 4,
      Pk T fam spec τ h l ((j : ℕ) + 1) U = scal j + rhsC fam h T l' α κ j U) :
    (fullModel T fam spec h l).IsCanonicalStep l' α κ := by
  obtain ⟨w⟩ := nonempty_relLog H.frame spec
  have hσ0 := sigma_nonneg_of H.toStepCtx hσ
  have hall := fun {U : CLeg M.dim → ℝ} (hU : ∃ R : ℝ, ∀ y, |U y| ≤ R) j => identity_all w H hσ h hl hl' α κ scal hid hU j
  obtain ⟨B, r, hB, hr, _, hV⟩ := chV_spec H.toStepCtx hσ h l
  set V := chV T fam spec τ h l with hVdef
  obtain ⟨r₀, hr₀, hexp⟩ := anchorLog_expansion (β := lBound l) H.toStepCtx hσ0 H.hhist H.proj (R₀ := 1) one_pos hB hr
  obtain ⟨C, c, hC, hc, hcmp⟩ := exists_torus_coef (σ := σ) (β := lBound l) H hB (r := r) (R₀ := 1) le_rfl
  obtain ⟨C₁, t₁, hC₁, ht₁, ht₁1, hR, _⟩ := rhsF_expansion H.toStepCtx hσ0 h l' α κ (R := 1) le_rfl
  refine ⟨Fin.cons 0 scal, r₀, C, c, hr₀, hC, hc, fun r₁ hr₁ hr₁0 m _ hm Y hY => ?_⟩
  obtain ⟨C', g₁, hC', hg₁, hE⟩ := hexp (DI.diag L h l) V hV r₁ hr₁ hr₁0 m
  have hUb : ∃ R : ℝ, ∀ y, |yFld Y y| ≤ R := ⟨1, fun y => hY _ _⟩
  let e : ℕ → ℝ := fun k => expCoef ((fullModel T fam spec h l).law m) (vCo (L := L) V Y) (wCo (L := L) V Y) k
  refine ⟨Fin.cons 0 fun j : Fin 4 => e ((j : ℕ) + 1) - rhsC fam h T l' α κ j (yFld Y), fun k => ?_, ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) k
    · simp only [Fin.cons_zero, sub_self, abs_zero]; positivity
    · simp only [Fin.cons_succ]
      have h1 := hcmp (DI.diag L h l) V hV m Y hY ((j : ℕ) + 1)
      have h2 := hall hUb j
      have h3 : e ((j : ℕ) + 1) - rhsC fam h T l' α κ j (yFld Y) - scal j =
          e ((j : ℕ) + 1) - Pk T fam spec τ h l ((j : ℕ) + 1) (yFld Y) := by rw [h2]; ring
      rw [h3]
      exact h1
  · -- the remainder is of order five
    have hO : (fun g : ℝ => (fullModel T fam spec h l).anchorLog m r₁ g Y -
        ((α + κ * g ^ 2) * (fullModel T fam spec h l).kinAnchor m (fun x => expG M T fun a => g * Y x a) +
          listsAt T l' ((g ^ 2)⁻¹ + α + κ * g ^ 2) (fun _ => True)
            (anchoredCfg (fun x => expG M T fun a => g * Y x a) 0)) -
        ∑ k : Fin 5, (Fin.cons 0 (fun j : Fin 4 => e ((j : ℕ) + 1) - rhsC fam h T l' α κ j (yFld Y)) : Fin 5 → ℝ) k *
          g ^ (k : ℕ)) =O[nhdsWithin 0 (Set.Ioi 0)] fun g : ℝ => g ^ 5 := by
      refine Asymptotics.IsBigO.of_bound (C' + C₁) ?_
      have hnear : Set.Ioc 0 (min g₁ t₁) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := Ioc_mem_nhdsGT (lt_min hg₁ ht₁)
      filter_upwards [hnear] with g hg
      have hg0 : 0 < g := hg.1
      have e1 : |(fullModel T fam spec h l).anchorLog m r₁ g Y - ∑ k ∈ Finset.Icc 1 4, g ^ k *
          expCoef ((fullModel T fam spec h l).law m) (vCo (L := L) V Y) (wCo (L := L) V Y) k| ≤ C' * g ^ 5 :=
        hE Y hY g hg0 (hg.2.trans (min_le_left _ _))
      have e2 := hR (yFld Y) (fun y => hY _ _) g hg0 (hg.2.trans (min_le_right _ _))
      have e3 : anchoredCfg (fun x => expG M T fun a => g * Y x a) 0 = cfgC T fun y => g * yFld Y y := by
        funext z; unfold anchoredCfg cfgC; rw [zero_add]; rfl
      have e4 : (α + κ * g ^ 2) * (fullModel T fam spec h l).kinAnchor m (fun x => expG M T fun a => g * Y x a) +
          listsAt T l' ((g ^ 2)⁻¹ + α + κ * g ^ 2) (fun _ => True)
            (anchoredCfg (fun x => expG M T fun a => g * Y x a) 0) = rhsF fam h T l' α κ g (yFld Y) := by
        rw [kinAnchor_eq H.frame h l m Y g, e3]; rfl
      rw [e4, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ, Fin.val_succ]
      rw [sum_Icc_eq fun k => g ^ k * expCoef ((fullModel T fam spec h l).law m) (vCo (L := L) V Y) (wCo (L := L) V Y) k] at e1
      have e5 : (fullModel T fam spec h l).anchorLog m r₁ g Y - rhsF fam h T l' α κ g (yFld Y) -
          ∑ j : Fin 4, (e ((j : ℕ) + 1) - rhsC fam h T l' α κ j (yFld Y)) * g ^ ((j : ℕ) + 1) =
          ((fullModel T fam spec h l).anchorLog m r₁ g Y - ∑ j : Fin 4, g ^ ((j : ℕ) + 1) * e ((j : ℕ) + 1)) -
            (rhsF fam h T l' α κ g (yFld Y) - ∑ j : Fin 4, g ^ ((j : ℕ) + 1) * rhsC fam h T l' α κ j (yFld Y)) := by
        simp only [sub_mul, Finset.sum_sub_distrib]
        have : ∀ f : Fin 4 → ℝ, ∑ j : Fin 4, f j * g ^ ((j : ℕ) + 1) = ∑ j : Fin 4, g ^ ((j : ℕ) + 1) * f j := fun f =>
          Finset.sum_congr rfl fun j _ => mul_comm _ _
        rw [this, this]; ring
      rw [e5, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hg0 5)]
      exact (abs_sub _ _).trans ((add_le_add e1 e2).trans (le_of_eq (by ring)))
    refine hO.trans_isLittleO ?_
    exact (Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (by norm_num : 4 < 5)).mono nhdsWithin_le_nhds

end StepRed

end PCMMassGap
