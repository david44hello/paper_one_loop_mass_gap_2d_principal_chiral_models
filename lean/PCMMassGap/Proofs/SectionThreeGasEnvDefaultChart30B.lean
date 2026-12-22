-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvDefaultLetter30B
import Mathlib

/-!
# Section 3, the gas of one step: the opened default of a chart

`v1.tex` lines 1041-1066. The predicted angles are tiny, so an angle that leaves the chart forces a field of the size
`√b`, far larger than `p`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open Classical Filter

/-- The cutoff of an angle is a smooth function. -/
lemma envd_contDiff_angleCut (d : ℕ) (ρ : ℝ) : ContDiff ℝ 8 fun ξ : Fin d → ℝ => StepModel.angleCut ρ ξ := by
  unfold StepModel.angleCut
  refine Real.smoothTransition.contDiff.comp (contDiff_const.sub (ContDiff.div_const ?_ _))
  refine ContDiff.sum fun a _ => ?_
  have h1 : ContDiff ℝ 8 fun ξ : Fin d → ℝ => ξ a := contDiff_pi.mp contDiff_id a
  exact h1.pow 2

/-- **Envelope of the opened default of a chart.** -/
theorem envd_letter_chart (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m → ∀ x, 𝒟.LetterBound m (.chart x) := by
  have hr₀ := ch.r₀_pos
  set d : ℝ := (M.dim : ℝ) with hd
  have hd1 : 1 ≤ d := by rw [hd]; exact_mod_cast M.dim_pos
  obtain ⟨Cs, hCs, hcomp⟩ := envd_comp (envd_contDiff_angleCut M.dim (ch.r₀ / 2))
    (isCompact_closedBall (0 : Fin M.dim → ℝ) ch.r₀) 1
  let A : ℝ := 64 * (4 * d / ch.r₀) ^ 2 + 4 * d / ch.r₀ + (Cs + 1) * 24 ^ 8
  refine (((mean_size M hM T hT ch K hd0 hd0_lt hσ).and (mean_along M hM T hT ch K hd0 hd0_lt hσ)).and
      ((envd_nums M hM T ch K d0 σ 1 fun _ _ _ _ => A).and (envd_pred_nums M hM T ch K d0 σ 0 0))).mono ?_
  rintro 𝒟 ⟨⟨hmean, halong⟩, N, N'⟩ m _ hm x
  have hq0 : 0 < 4 * d / ch.r₀ := by positivity
  have hAs : (Cs + 1) * 24 ^ 8 ≤ A := le_add_of_nonneg_left (by positivity)
  have hA64 : (64 : ℝ) ≤ A := le_trans (by nlinarith) hAs
  have hA1 : (1 : ℝ) ≤ A := by linarith
  rw [max_eq_right hA1] at N
  have hA0 : 0 < A := by linarith
  have hAq : 4 * d / ch.r₀ ≤ A := by
    have h1 : 0 ≤ 64 * (4 * d / ch.r₀) ^ 2 := by positivity
    have h2 : 0 ≤ (Cs + 1) * 24 ^ 8 := by positivity
    change _ ≤ 64 * (4 * d / ch.r₀) ^ 2 + 4 * d / ch.r₀ + (Cs + 1) * 24 ^ 8
    linarith
  have hAq2 : 64 * (4 * d / ch.r₀) ^ 2 ≤ A := by
    have h2 : 0 ≤ (Cs + 1) * 24 ^ 8 := by positivity
    change _ ≤ 64 * (4 * d / ch.r₀) ^ 2 + 4 * d / ch.r₀ + (Cs + 1) * 24 ^ 8
    linarith
  have ht := N.t_pos
  have hR := N.one_le_R
  have hb := N.b_pos hA0
  have hX : ∀ Y, torusSiteDist m (blockOfFine m 𝒟.L x) Y ≤ 𝒟.R' / 4 → Y ∈ 𝒟.supp m (.chart x) := fun Y hY =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, Finset.mem_singleton_self _, hY.trans (Nat.div_le_self _ _)⟩
  have hsupp : blockOfFine m 𝒟.L x ∈ 𝒟.supp m (.chart x) := hX _ (by rw [torusSiteDist_self]; exact Nat.zero_le _)
  have hval : ∀ (τ : ℝ) (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) u tag Z,
      𝒟.atomVal m τ Pt V u tag Z (.chart x) = StepModel.angleCut (ch.r₀ / 2) (𝒟.ang m Pt V u Z x) - 1 :=
    fun τ Pt V u tag Z => by
      change StepModel.angleCut (𝒟.chart.r₀ / 2) (𝒟.ang m Pt V u Z x) - 1 = _
      rw [N.chart_r]
  have hmaj : 𝒟.maj m (.chart x) = Real.exp (-(2 * 𝒟.p)) := rfl
  have hgrow : 𝒟.growth m (.chart x) = ((𝒟.R : ℝ) ^ 4)⁻¹ := rfl
  -- inside the chart the default holds
  have hone : ∀ ξ : Fin M.dim → ℝ, ∑ a, ξ a ^ 2 ≤ (ch.r₀ / 2) ^ 2 → StepModel.angleCut (ch.r₀ / 2) ξ = 1 := by
    intro ξ hξ
    unfold StepModel.angleCut
    refine Real.smoothTransition.one_of_one_le ?_
    have : (∑ a, ξ a ^ 2) / (ch.r₀ / 2) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hξ
    linarith
  have hgain : ∀ (Pt : Finset (Seed m 𝒟.L)), x ∉ 𝒟.hole m Pt → ∀ V : TorusConfig M m,
      (∀ e' : TorusBond m, bondEnd1 e' ∈ 𝒟.supp m (.chart x) → bondEnd2 e' ∈ 𝒟.supp m (.chart x) →
        (.inr (.inr e') : Seed m 𝒟.L) ∉ Pt → torusBondChord M m V e' ≤ 4 * 𝒟.t') → ∀ u Z,
      (ch.r₀ / 2) ^ 2 ≤ ∑ a, 𝒟.ang m Pt V u Z x a ^ 2 →
        64 * (𝒟.R : ℝ) ^ 4 * 𝒟.p ≤ 𝒟.fieldSq m (.chart x) Z := by
    intro Pt hx V hV u Z hfail
    have h1 := 𝒟.envd_ang_le m hx hsupp (hmean m hm Pt x _ hX V hV u) Z
    have hang0 : 0 ≤ 𝒟.envdAng (𝒟.fieldSq m (.chart x) Z) := by unfold GasData.envdAng; positivity
    have h2 : ch.r₀ / 2 ≤ d * 𝒟.envdAng (𝒟.fieldSq m (.chart x) Z) :=
      le_of_sq_le_sq (hfail.trans (envd_sq_sum_le M.dim_pos h1)) (by positivity)
    have h3 := N.mean_small hq0.le hAq
    unfold GasData.envdAng at h2
    refine N.gain_one hA0 (κ := ch.r₀ / (4 * d)) (by positivity) ?_ (𝒟.envd_fieldSq_nonneg m _ Z) ?_
    · have h4 : (4 * d / ch.r₀) ^ 2 * (ch.r₀ / (4 * d)) ^ 2 = 1 := by
        rw [← mul_pow, div_mul_div_comm, mul_comm (4 * d), div_self (by positivity), one_pow]
      have h5 := mul_le_mul_of_nonneg_right hAq2 (sq_nonneg (ch.r₀ / (4 * d)))
      linarith
    · have h4 : d * ((𝒟.R : ℝ) ^ 9 * 𝒟.t) ≤ ch.r₀ / 4 := by
        rw [div_mul_eq_mul_div, div_le_one hr₀] at h3; linarith
      rw [div_le_iff₀ (by positivity)]
      linarith
  refine ⟨fun τ hτ Pt hfree V hV u tag Z => ?_, fun B hB r v z hv hz V hV u tag Z => ?_⟩
  · -- the size
    rw [hval, hmaj, hgrow]
    have hτ4 : τ ≤ 4 * 𝒟.t' := by have := N'.t'_pos; rcases hτ with rfl | rfl <;> linarith
    by_cases hc : ∑ a, 𝒟.ang m Pt V u Z x a ^ 2 ≤ (ch.r₀ / 2) ^ 2
    · rw [hone _ hc, sub_self, abs_zero]; positivity
    · refine N.pay_size ?_ (hgain Pt hfree V (fun e' h1 h2 h3 => (hV e' h1 h2 h3).trans hτ4) u Z (not_le.mp hc).le)
      have h1 := envd_transition_mem (2 - (∑ a, 𝒟.ang m Pt V u Z x a ^ 2) / (ch.r₀ / 2) ^ 2)
      unfold StepModel.angleCut
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  · -- the derivatives
    simp only [hval]
    rw [hmaj, hgrow]
    set S := 𝒟.fieldSq m (.chart x) Z with hS
    have hxh : x ∉ 𝒟.hole m ∅ := by rw [𝒟.hole_empty]; exact Finset.notMem_empty x
    have hVgood := envd_small_good hV (∅ : Finset (Seed m 𝒟.L))
    set ξ : (Fin r → ℝ) → Fin M.dim → ℝ := fun θ =>
      𝒟.ang m ∅ (moveCfg M 𝒟.T v θ V) u (Z + ∑ k, θ k • z k) x with hξ
    obtain ⟨hmc, hmD⟩ := halong m hm x _ hX B hB r v hv V hV u
    -- the part of the field
    have hz1 : ∀ k a, |Real.sqrt 𝒟.b⁻¹ * z k (x, a)| ≤ 2 * B := by
      intro k a
      have h3 : |z k (x, a)| ≤ 𝒟.p * B := by
        refine abs_le_of_sq_le_sq ?_ (by have := N.one_le_p; positivity)
        exact (Finset.single_le_sum (f := fun a => z k (x, a) ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ a)).trans (hz k x hsupp)
      have h4 : Real.sqrt 𝒟.b⁻¹ * 𝒟.p ≤ 2 := by
        refine le_of_sq_le_sq ?_ (by norm_num)
        rw [mul_pow, Real.sq_sqrt (inv_pos.mpr hb).le, inv_mul_le_iff₀ hb]
        have h5 : 𝒟.b * 𝒟.t ^ 2 ≤ 𝒟.b * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ht.le N.t_le_one) hb.le
        linarith [N.width]
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc Real.sqrt 𝒟.b⁻¹ * |z k (x, a)| ≤ Real.sqrt 𝒟.b⁻¹ * (𝒟.p * B) :=
            mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
        _ = Real.sqrt 𝒟.b⁻¹ * 𝒟.p * B := by ring
        _ ≤ 2 * B := mul_le_mul_of_nonneg_right h4 (by linarith)
    obtain ⟨hwc, hwD⟩ := envd_linear_rate (fun k a => Real.sqrt 𝒟.b⁻¹ * z k (x, a)) (by linarith) hz1
    set ℓ : (Fin r → ℝ) → Fin M.dim → ℝ := fun θ a => ∑ k, θ k * (Real.sqrt 𝒟.b⁻¹ * z k (x, a)) with hℓ
    have hξeq : ξ = fun θ => 𝒟.mean m ∅ (moveCfg M 𝒟.T v θ V) u x +
        (ℓ θ + fun a => Real.sqrt 𝒟.b⁻¹ * Z (x, a)) := by
      funext θ a
      simp only [hξ, 𝒟.envd_ang_eq m hxh, Pi.add_apply, hℓ]
      have h1 : (Z + ∑ k, θ k • z k : GasData.Field M m 𝒟.L) (x, a) = Z (x, a) + ∑ k, θ k * z k (x, a) := by
        simp [WithLp.ofLp_sum, Finset.sum_apply]
      rw [h1, mul_add, Finset.mul_sum, add_comm (Real.sqrt 𝒟.b⁻¹ * Z (x, a))]
      congr 2
      exact Finset.sum_congr rfl fun k _ => by ring
    have hℓc : ContDiffAt ℝ 8 (fun θ => ℓ θ + fun a => Real.sqrt 𝒟.b⁻¹ * Z (x, a)) 0 :=
      hwc.contDiffAt.add contDiffAt_const
    have hξc : ContDiffAt ℝ 8 ξ 0 := by rw [hξeq]; exact hmc.add hℓc
    have hξ0 : ξ 0 = 𝒟.ang m ∅ V u Z x := by
      simp only [hξ, moveCfg_zero, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    set f : (Fin r → ℝ) → ℝ := fun θ => StepModel.angleCut (ch.r₀ / 2) (ξ θ) - 1 with hf
    by_cases hc : ∑ a, ξ 0 a ^ 2 < (ch.r₀ / 2) ^ 2
    · -- the default holds near the base point
      have hzero : f =ᶠ[𝓝 0] fun _ => 0 := by
        have h1 : ContinuousAt (fun θ => ∑ a, ξ θ a ^ 2) 0 := tendsto_finsetSum _ fun a _ =>
          (((continuous_apply a).continuousAt.comp hξc.continuousAt).pow 2)
        filter_upwards [h1.eventually_lt (continuousAt_const (y := (ch.r₀ / 2) ^ 2)) hc] with θ hθ
        simp only [hf]
        rw [hone _ hθ.le, sub_self]
      have hj := (envd_jet_const (E := Fin r → ℝ) (x := 0) (K := 0) (D := 0) (0 : ℝ) (by simp) le_rfl).congr hzero
      refine ⟨hj.1, fun hr => (hj.mixed hr).trans ?_⟩
      rw [zero_mul]; positivity
    · have hSbig := hgain ∅ hxh V hVgood u Z (by rw [← hξ0]; exact not_lt.mp hc)
      have hjet : ∀ D : ℝ, 1 ≤ D → (∀ j : ℕ, 1 ≤ j → j ≤ 8 → ‖iteratedFDeriv ℝ j ξ 0‖ ≤ D ^ j) →
          EnvdJet f 0 (Cs + 1) D := by
        intro D hD h1
        by_cases hbig : ‖ξ 0‖ ≤ ch.r₀
        · have h2 := hcomp (by linarith : (0 : ℝ) ≤ D) hξc (mem_closedBall_zero_iff.mpr hbig)
            (fun j hj1 hj => by rw [one_mul]; exact h1 j hj1 hj)
          refine (h2.add (envd_jet_const (-1 : ℝ) (by simp) (by linarith))).congr (Eventually.of_forall fun θ => ?_)
          simp only [hf]; ring
        · -- far outside the chart the cutoff vanishes
          have h2 : ∀ᶠ θ in 𝓝 0, ch.r₀ < ‖ξ θ‖ :=
            (continuousAt_const (y := ch.r₀)).eventually_lt hξc.continuousAt.norm (not_le.mp hbig)
          refine (envd_jet_const (E := Fin r → ℝ) (x := 0) (K := Cs + 1) (D := D) (-1 : ℝ) (by simp; linarith)
            (by linarith)).congr ?_
          filter_upwards [h2] with θ hθ
          have h3 : ch.r₀ ^ 2 ≤ ∑ a, ξ θ a ^ 2 := by
            by_contra hlt
            have h4 : ‖ξ θ‖ ≤ ch.r₀ := (pi_norm_le_iff_of_nonneg hr₀.le).mpr fun a => by
              rw [Real.norm_eq_abs]
              refine abs_le_of_sq_le_sq ?_ hr₀.le
              exact (Finset.single_le_sum (f := fun a => ξ θ a ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)).trans
                (not_le.mp hlt).le
            linarith
          simp only [hf]
          unfold StepModel.angleCut
          rw [Real.smoothTransition.zero_of_nonpos]
          · ring
          · have h4 : 2 ≤ (∑ a, ξ θ a ^ 2) / (ch.r₀ / 2) ^ 2 := by
              rw [le_div_iff₀ (by positivity)]
              nlinarith [sq_nonneg ch.r₀]
            linarith
      constructor
      · obtain ⟨D, hD1, hD⟩ := envd_exists_rate (fun _ : Unit => ξ) 0
        exact (hjet D hD1 (hD ())).1
      · intro hr
        have hD1 : 1 ≤ 24 * (𝒟.R * B) := by nlinarith
        refine N.finish hr hB (hjet (24 * (𝒟.R * B)) hD1 fun j hj1 hj => ?_) (by positivity) (c := 24) (by norm_num) ?_
          hAs hA64 hSbig
        · -- derivatives of the angle
          have h1 : iteratedFDeriv ℝ j ξ 0 = iteratedFDeriv ℝ j (fun θ => 𝒟.mean m ∅ (moveCfg M 𝒟.T v θ V) u x) 0 +
              iteratedFDeriv ℝ j (fun θ => ℓ θ + fun a => Real.sqrt 𝒟.b⁻¹ * Z (x, a)) 0 := by
            rw [hξeq]
            exact iteratedFDeriv_add_apply (hmc.of_le (envd_order hj)) (hℓc.of_le (envd_order hj))
          have h2 : iteratedFDeriv ℝ j (fun θ => ℓ θ + fun a => Real.sqrt 𝒟.b⁻¹ * Z (x, a)) 0 = iteratedFDeriv ℝ j ℓ 0 := by
            have h3 := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := j) (x := (0 : Fin r → ℝ)) (f := ℓ)
              (g := fun _ => fun a => Real.sqrt 𝒟.b⁻¹ * Z (x, a)) (hwc.contDiffAt.of_le (envd_order hj)) contDiffAt_const
            rw [iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, add_zero] at h3
            exact h3
          have hℓD : ‖iteratedFDeriv ℝ j ℓ 0‖ ≤ (16 * B) ^ j := (hwD hr j hj1).trans (le_of_eq (by ring))
          rw [h1, h2]
          have h3 := hmD hr j hj
          have h4 : (𝒟.R * B) ^ j * ((𝒟.R : ℝ) ^ 9 * 𝒟.t) ≤ (𝒟.R * B) ^ j := by
            refine mul_le_of_le_one_right (by positivity) ?_
            have := N.mean_small zero_le_one hA1
            rwa [one_mul] at this
          have h5 : (16 * B) ^ j ≤ (16 * (𝒟.R * B)) ^ j := by
            refine pow_le_pow_left₀ (by positivity) ?_ j
            nlinarith
          have h6 : (𝒟.R * B) ^ j + (16 * (𝒟.R * B)) ^ j ≤ (24 * (𝒟.R * B)) ^ j := by
            refine (pow_add_pow_le (by positivity) (by positivity) (by omega)).trans ?_
            exact pow_le_pow_left₀ (by positivity) (by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 𝒟.R) (by linarith : (0 : ℝ) ≤ B)]) j
          exact (norm_add_le _ _).trans ((add_le_add (h3.trans h4) (hℓD.trans h5)).trans h6)
        · -- the rate is below the paid one
          have hang0 : 0 ≤ 𝒟.envdAng S := by unfold GasData.envdAng; positivity
          have h1 : (𝒟.R : ℝ) ≤ (𝒟.R : ℝ) ^ 12 := le_self_pow₀ hR (by norm_num)
          have h2 : 1 ≤ Real.exp (𝒟.R * 𝒟.envdAng S) := Real.one_le_exp (by positivity)
          have h3 : 1 ≤ (𝒟.t⁻¹) ^ 3 := one_le_pow₀ N.one_le_tinv
          have h4 : (𝒟.R : ℝ) ≤ (𝒟.R : ℝ) ^ 12 * Real.exp (𝒟.R * 𝒟.envdAng S) * (𝒟.t⁻¹) ^ 3 := by
            have h5 : (𝒟.R : ℝ) ^ 12 ≤ (𝒟.R : ℝ) ^ 12 * Real.exp (𝒟.R * 𝒟.envdAng S) :=
              le_mul_of_one_le_right (by positivity) h2
            exact h1.trans (h5.trans (le_mul_of_one_le_right (by positivity) h3))
          calc 24 * (𝒟.R * B) = 24 * B * 𝒟.R := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

end PCMMassGap
