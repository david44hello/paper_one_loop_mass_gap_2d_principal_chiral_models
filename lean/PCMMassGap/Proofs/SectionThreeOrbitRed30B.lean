-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitCurve30B
import Mathlib

/-!
# Section 3, the canonical orbit: reduction of the canonical step

`canonicalStep_of_identity`: the canonical step holds as soon as the coefficients on `ℤ²` equal constants plus the coefficients of the new
lists and of the kinetic energy, for the fields that vanish at the anchor.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

section Red

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ : ℝ}

/-! ### 1. The coefficients along the curve -/

lemma exp_tendsto_zero {c : ℝ} (hc : 0 < c) (b : ℝ) :
    Filter.Tendsto (fun n : ℕ => b * Real.exp (-c * ((n + 4 : ℕ) : ℝ))) Filter.atTop (nhds 0) := by
  have h5 : Filter.Tendsto (fun n : ℕ => Real.exp (-c * ((n + 4 : ℕ) : ℝ))) Filter.atTop (nhds 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have h6 : Filter.Tendsto (fun n : ℕ => ((n + 4 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 4)
    exact h6.const_mul_atTop_of_neg (by linarith)
  simpa using h5.const_mul b

/-- Coefficients on a torus approach the coefficients on `ℤ²`. -/
lemma expCoef_tendsto (H : TorCtx M T L fam spec τ) (hσ : 7 * τ ≤ σ * L) (h : ℕ) (l : CanonLists M σ) (k : ℕ) {R : ℝ}
    (hR : 1 ≤ R) {Yn : ∀ n : ℕ, TorusSite (n + 4) → Fin M.dim → ℝ} {U : CLeg M.dim → ℝ}
    (hY : ∀ n x a, |Yn n x a| ≤ R) (hlim : ∀ y, ∀ᶠ n in Filter.atTop, yFld (Yn n) y = U y) :
    Filter.Tendsto (fun n => expCoef ((fullModel T fam spec h l).law (n + 4)) (vCo (L := L) (chV T fam spec τ h l) (Yn n))
      (wCo (L := L) (chV T fam spec τ h l) (Yn n)) k) Filter.atTop (nhds (Pk T fam spec τ h l k U)) := by
  obtain ⟨B, r, hB, hr, _, hV⟩ := chV_spec H.toStepCtx hσ h l
  obtain ⟨C, c, hC, hc, hcmp⟩ := exists_torus_coef (σ := σ) (β := lBound l) H hB (r := r) hR
  have h1 : Filter.Tendsto (fun n => ((kFam L (planeCov fam h) (chV T fam spec τ h l) k).ev (yFld (Yn n))).1)
      Filter.atTop (nhds ((kFam L (planeCov fam h) (chV T fam spec τ h l) k).ev U).1) :=
    kFam_tendsto H.toStepCtx hV k (Yn := fun n => yFld (Yn n)) (fun n y => hY n _ _) hlim
  have h2 : Filter.Tendsto (fun n => expCoef ((fullModel T fam spec h l).law (n + 4))
      (vCo (L := L) (chV T fam spec τ h l) (Yn n)) (wCo (L := L) (chV T fam spec τ h l) (Yn n)) k -
        ((kFam L (planeCov fam h) (chV T fam spec τ h l) k).ev (yFld (Yn n))).1) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (fun n => ?_) (exp_tendsto_zero hc C)
    exact hcmp (DI.diag L h l) _ hV (n + 4) (Yn n) (hY n) k
  have h3 := h2.add h1
  simp only [sub_add_cancel, zero_add] at h3
  exact h3

set_option maxHeartbeats 800000 in
/-- **The sum of the coefficients is constant along the curve through order four.** -/
theorem pk_curve (w : RelLog T) (H : TorCtx M T L fam spec τ) (hσ : 7 * τ ≤ σ * L) (h : ℕ) {l : CanonLists M σ}
    (hl : l.IsInvariant T) {U : CLeg M.dim → ℝ} (hU : ∃ R : ℝ, ∀ y, |U y| ≤ R) :
    (fun t : ℝ => ∑ k ∈ Finset.Icc 1 4, t ^ k * (Pk T fam spec τ h l k U - Pk T fam spec τ h l k (Jc w U t))) ∈
      powSpan 5 124 := by
  obtain ⟨R₁, hR₁⟩ := hU
  set R : ℝ := |R₁| + 1 with hR
  have hR1 : 1 ≤ R := by rw [hR]; linarith [abs_nonneg R₁]
  have hR0 : 0 < R := by linarith
  have hUR : ∀ y, |U y| ≤ R := fun y => (hR₁ y).trans (by rw [hR]; linarith [le_abs_self R₁])
  have hσ0 := sigma_nonneg_of H.toStepCtx hσ
  obtain ⟨B, r, hB, hr, _, hV⟩ := chV_spec H.toStepCtx hσ h l
  set V := chV T fam spec τ h l with hVdef
  let Yn : ∀ n : ℕ, TorusSite (n + 4) → Fin M.dim → ℝ := fun n => restr (n + 4) U
  have hYn : ∀ n x a, |Yn n x a| ≤ R := fun n x a => hUR _
  -- the families on the tori
  choose Q b hQ hQlen hQev using fun n k => exists_torus_fam (σ := σ) H hB h (vbound_zero hV) l (n + 4) k
  let e : ∀ n : ℕ, (TorusSite (n + 4) → Fin M.dim → ℝ) → ℕ → ℝ := fun n Y k =>
    expCoef ((fullModel T fam spec h l).law (n + 4)) (vCo (L := L) V Y) (wCo (L := L) V Y) k
  have hJb : ∀ n t x a, |Jt w (Yn n) t x a| ≤ 6 * (w.B * R ^ 6 * (1 + |t|) ^ 6) := fun n t x a =>
    jc_le w hR1 (hYn n x) (hYn n 0) t a
  let f : ℕ → ℝ → ℝ := fun n t => ∑ k ∈ Finset.Icc 1 4, t ^ k * (e n (Yn n) k - e n (Jt w (Yn n) t) k)
  -- each is a polynomial
  have hpoly : ∀ n, f n ∈ powSpan 0 124 := fun n => by
    have h1 : f n = ∑ k ∈ Finset.Icc 1 4, fun t : ℝ => (t ^ k * 1) * (e n (Yn n) k - e n (Jt w (Yn n) t) k) := by
      funext t; rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [mul_one]
    rw [h1]
    refine Submodule.sum_mem _ fun k hk => ?_
    have hk4 := (Finset.mem_Icc.mp hk).2
    have h2 : (fun t : ℝ => e n (Jt w (Yn n) t) k) ∈ powSpan 0 (24 * 5) := by
      have h3 := Fam.ev_powSpan le_rfl (fun y => one_le_cwt le_rfl y) (hQ n k) (fun i _ => hQlen n k i) (q := 5)
        (J := fun t => Jc w (yFld (Yn n)) t) (fun y => Jc_powSpan w _ y) fun t => ⟨6 * (w.B * R ^ 6 * (1 + |t|) ^ 6), fun y => by
          rw [← yFld_Jt]; exact hJb n t _ _⟩
      refine Eq.mp (congrArg (· ∈ powSpan 0 (24 * 5)) (funext fun t => ?_)) h3
      change ((Q n k).ev (Jc w (yFld (Yn n)) t)).1 = e n (Jt w (Yn n) t) k
      rw [← yFld_Jt]
      exact (hQev n k (Jt w (Yn n) t) ⟨_, hJb n t⟩).symm
    have h4 : (fun t : ℝ => e n (Yn n) k - e n (Jt w (Yn n) t) k) ∈ powSpan 0 (24 * 5) := by
      have h5 : (fun _ : ℝ => e n (Yn n) k) ∈ powSpan 0 (24 * 5) := by
        have := powSpan_pow (a := 0) (N := 24 * 5) (i := 0) le_rfl (by norm_num) (e n (Yn n) k)
        simpa using this
      exact Submodule.sub_mem _ h5 h2
    exact powSpan_mono (Nat.zero_le _) (by omega) (powSpan_mul (powSpan_pow (a := 0) (N := 4) (Nat.zero_le k) hk4 1) h4)
  -- each is of order five
  have hwB := w.B_nonneg
  set Rb : ℝ := R + 6 * (w.B * R ^ 6 * (1 + 1) ^ 6) + w.B * R ^ 7 with hRb
  have hRb1 : 0 ≤ 6 * (w.B * R ^ 6 * (1 + 1) ^ 6) := by positivity
  have hRb2 : 0 ≤ w.B * R ^ 7 := by positivity
  have horder : ∀ n, f n ∈ powSpan 5 124 := fun n => by
    obtain ⟨r₀, hr₀, hexp⟩ := anchorLog_expansion (β := lBound l) H.toStepCtx hσ0 H.hhist H.proj
      (R₀ := Rb) (by linarith) hB hr
    obtain ⟨ρ₀, hρ₀, htr⟩ := anchorLog_translate w H.toStepCtx hσ0 h hl
    set r₁ := min r₀ ρ₀ with hr₁
    have hr₁0 : 0 < r₁ := lt_min hr₀ hρ₀
    obtain ⟨C', g₁, hC', hg₁, hE⟩ := hexp (DI.diag L h l) V hV r₁ hr₁0 (min_le_left _ _) (n + 4)
    -- Lipschitz bounds of the four coefficients
    choose Cl hCl0 hCl using fun k => (Q n k).ev_lipschitz le_rfl (fun y => one_le_cwt le_rfl y) (hQ n k)
      (fun i _ => hQlen n k i) (R := Rb) (by linarith)
    set t₁ : ℝ := min (min 1 g₁) (min (w.r / R) (ρ₀ / R)) with ht₁
    have ht₁0 : 0 < t₁ := lt_min (lt_min one_pos hg₁) (lt_min (div_pos w.r_pos hR0) (div_pos hρ₀ hR0))
    refine powSpan_of_order (hpoly n) (t₀ := t₁) (C := 2 * C' + ∑ k ∈ Finset.Icc 1 4, Cl k * (w.B * R ^ 7)) ht₁0
      fun t ht htt => ?_
    have ht1 : t ≤ 1 := htt.trans ((min_le_left _ _).trans (min_le_left _ _))
    have htg : t ≤ g₁ := htt.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hw1 : t * R ≤ w.r := (le_div_iff₀ hR0).mp (htt.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hw2 : t * R ≤ ρ₀ := (le_div_iff₀ hR0).mp (htt.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hZJ : ∀ x a, |Zt w (Yn n) t x a - Jt w (Yn n) t x a| ≤ w.B * R ^ 7 * t ^ 6 := fun x a =>
      zc_sub_jc w hR1 (hYn n x) (hYn n 0) ht hw1 a
    have hJ1 : ∀ x a, |Jt w (Yn n) t x a| ≤ 6 * (w.B * R ^ 6 * (1 + 1) ^ 6) := fun x a => by
      refine (hJb n t x a).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by norm_num))
      rw [abs_of_pos ht]
      exact pow_le_pow_left₀ (by linarith) (by linarith) 6
    have hJR : ∀ x a, |Jt w (Yn n) t x a| ≤ Rb := fun x a => (hJ1 x a).trans (by linarith)
    have hZR : ∀ x a, |Zt w (Yn n) t x a| ≤ Rb := fun x a => by
      have e1 : Zt w (Yn n) t x a = (Zt w (Yn n) t x a - Jt w (Yn n) t x a) + Jt w (Yn n) t x a := by ring
      rw [e1]
      have e2 : w.B * R ^ 7 * t ^ 6 ≤ w.B * R ^ 7 := mul_le_of_le_one_right hRb2 (pow_le_one₀ ht.le ht1)
      exact (abs_add_le _ _).trans ((add_le_add ((hZJ x a).trans e2) (hJ1 x a)).trans (by linarith))
    have hYR : ∀ x a, |Yn n x a| ≤ Rb := fun x a => (hYn n x a).trans (by linarith)
    -- the three differences
    have d1 := hE (Yn n) hYR t ht htg
    have d2 := hE (Zt w (Yn n) t) hZR t ht htg
    have d3 : ∀ k, |e n (Zt w (Yn n) t) k - e n (Jt w (Yn n) t) k| ≤ Cl k * (w.B * R ^ 7 * t ^ 6) := fun k => by
      change |expCoef _ _ _ k - expCoef _ _ _ k| ≤ _
      rw [hQev n k _ ⟨Rb, hZR⟩, hQev n k _ ⟨Rb, hJR⟩]
      have h1 := hCl k (yFld (Zt w (Yn n) t)) (yFld (Jt w (Yn n) t)) (w.B * R ^ 7 * t ^ 6) (by positivity)
        (fun y => hZR _ _) (fun y => hJR _ _) fun y => hZJ _ _
      refine le_trans (le_trans (le_of_eq ?_) (norm_fst_le _)) h1
      rw [Real.norm_eq_abs, Prod.fst_sub]
    have d4 : (fullModel T fam spec h l).anchorLog (n + 4) r₁ t (Zt w (Yn n) t) =
        (fullModel T fam spec h l).anchorLog (n + 4) r₁ t (Yn n) :=
      htr r₁ hr₁0 (min_le_right _ _) (n + 4) R hR1 (Yn n) (hYn n) t ht hw1 hw2
    have d1' : |(fullModel T fam spec h l).anchorLog (n + 4) r₁ t (Yn n) -
        ∑ k ∈ Finset.Icc 1 4, t ^ k * e n (Yn n) k| ≤ C' * t ^ 5 := d1
    have d2' : |(fullModel T fam spec h l).anchorLog (n + 4) r₁ t (Yn n) -
        ∑ k ∈ Finset.Icc 1 4, t ^ k * e n (Zt w (Yn n) t) k| ≤ C' * t ^ 5 := by rw [← d4]; exact d2
    have d5 : |∑ k ∈ Finset.Icc 1 4, t ^ k * (e n (Zt w (Yn n) t) k - e n (Jt w (Yn n) t) k)| ≤
        (∑ k ∈ Finset.Icc 1 4, Cl k * (w.B * R ^ 7)) * t ^ 5 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [abs_mul, abs_of_nonneg (pow_nonneg ht.le _)]
      have h1 : t ^ k * t ^ 6 ≤ t ^ 5 := by
        rw [← pow_add]; exact pow_le_pow_of_le_one ht.le ht1 (by omega)
      calc _ ≤ t ^ k * (Cl k * (w.B * R ^ 7 * t ^ 6)) := mul_le_mul_of_nonneg_left (d3 k) (pow_nonneg ht.le _)
        _ = Cl k * (w.B * R ^ 7) * (t ^ k * t ^ 6) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (mul_nonneg (hCl0 k) hRb2)
    have hsplit : f n t = (((fullModel T fam spec h l).anchorLog (n + 4) r₁ t (Yn n) -
        ∑ k ∈ Finset.Icc 1 4, t ^ k * e n (Zt w (Yn n) t) k) - ((fullModel T fam spec h l).anchorLog (n + 4) r₁ t (Yn n) -
          ∑ k ∈ Finset.Icc 1 4, t ^ k * e n (Yn n) k)) +
        ∑ k ∈ Finset.Icc 1 4, t ^ k * (e n (Zt w (Yn n) t) k - e n (Jt w (Yn n) t) k) := by
      simp only [f, mul_sub, Finset.sum_sub_distrib]; ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add d2' d1')) d5).trans (le_of_eq (by ring)))
  -- the limit
  refine powSpan_of_tendsto (F := Filter.atTop) horder fun t => ?_
  refine tendsto_finsetSum _ fun k _ => Filter.Tendsto.const_mul _ (Filter.Tendsto.sub ?_ ?_)
  · exact expCoef_tendsto H hσ h l k hR1 hYn fun y => (yFld_restr U y.1).mono fun n hn => hn y.2
  · refine expCoef_tendsto H hσ h l k (R := 6 * (w.B * R ^ 6 * (1 + |t|) ^ 6) + 1) (by
      have := w.B_nonneg; have : 0 ≤ 6 * (w.B * R ^ 6 * (1 + |t|) ^ 6) := by positivity
      linarith) (Yn := fun n => Jt w (Yn n) t) (fun n x a => (hJb n t x a).trans (by linarith)) fun y => ?_
    filter_upwards [yFld_restr U y.1, yFld_restr U (0, 0)] with n h1 h2
    rw [yFld_Jt]
    unfold Jc
    have e1 : (fun a => yFld (Yn n) (y.1, a)) = fun a => U (y.1, a) := funext h1
    have e2 : (fun a => yFld (Yn n) ((0, 0), a)) = fun a => U ((0, 0), a) := funext h2
    rw [e1, e2]

end Red

end PCMMassGap
