-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.1 Proof: Lemma 5.1 (Terminal Alignment via Relative Entropy)

Complete proof of `PCMMassGap.lemma_5_1_terminal_entropy` directly on concrete
infinite-volume DLR Gibbs states `IsGibbsState`, concrete periodic torus measures
`torusGibbsMeasure`, concrete block Markov kernels `B.iteratedBlockKernel`, and
Mathlib's `InformationTheory.klDiv` + `InformationTheory.klDiv_comp_right_le`.
-/

public section

namespace PCMMassGap.Proofs

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory ProbabilityTheory InformationTheory

/-! ### KL bound from uniform likelihood-ratio domination `μ ≤ exp(C) • ν` -/

/-- If probability measures `μ, ν` satisfy `μ ≤ ENNReal.ofReal (Real.exp C) • ν` with `0 ≤ C`,
then `klDiv μ ν ≤ ENNReal.ofReal C`. Proved cleanly via `klDiv_eq_lintegral_klFun_of_ac`
and `klFun x = x log x + 1 - x ≤ C x + 1 - x` on `[0, exp C]`. -/
public lemma klDiv_le_of_le_exp_smul {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {C : ℝ} (hC : 0 ≤ C) (hle : μ ≤ ENNReal.ofReal (Real.exp C) • ν) :
    klDiv μ ν ≤ ENNReal.ofReal C := by
  have hμν : μ ≪ ν := by
    intro s hs
    have h1 := hle s
    rw [Measure.smul_apply, smul_eq_mul, hs, mul_zero] at h1
    exact nonpos_iff_eq_zero.mp h1
  have hrn_le : μ.rnDeriv ν ≤ᵐ[ν] fun _ => ENNReal.ofReal (Real.exp C) := by
    set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp C)
    set ci : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-C))
    have hc_ne0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos C)).ne'
    have hc_netop : c ≠ ⊤ := ENNReal.ofReal_ne_top
    have hci_netop : ci ≠ ⊤ := ENNReal.ofReal_ne_top
    have hmul1 : ci * c = 1 := by
      dsimp only [ci, c]
      rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)), ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, ENNReal.ofReal_one]
    have hle_c : ci • μ ≤ ν := by
      intro s
      have h1 := hle s
      rw [Measure.smul_apply, smul_eq_mul] at h1 ⊢
      calc ci * μ s ≤ ci * (c * ν s) := mul_le_mul' (le_refl _) h1
        _ = (ci * c) * ν s := (mul_assoc _ _ _).symm
        _ = ν s := by rw [hmul1, one_mul]
    have h1 := Measure.rnDeriv_le_one_of_le hle_c
    have h2 := Measure.rnDeriv_smul_left_of_ne_top μ ν (r := ci) hci_netop
    filter_upwards [h1, h2] with a ha1 ha2
    have ha1' : ci * μ.rnDeriv ν a ≤ 1 := by simpa [ha2] using ha1
    calc μ.rnDeriv ν a = (c * ci) * μ.rnDeriv ν a := by
          rw [mul_comm c ci, hmul1, one_mul]
      _ = c * (ci * μ.rnDeriv ν a) := mul_assoc _ _ _
      _ ≤ c * 1 := mul_le_mul' (le_refl _) ha1'
      _ = c := mul_one _
  have hkl_le : ∀ x : ℝ, 0 ≤ x → x ≤ Real.exp C → klFun x ≤ C * x + 1 - x := by
    intro x hx0 hxC
    unfold klFun
    by_cases hx : x = 0
    · subst hx; simp
    · have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
      have hlog : Real.log x ≤ C := by
        have := Real.log_le_log hx_pos hxC
        rwa [Real.log_exp] at this
      have hmul : x * Real.log x ≤ x * C := mul_le_mul_of_nonneg_left hlog hx0
      linarith
  have hrn_int : Integrable (fun a => (μ.rnDeriv ν a).toReal) ν :=
    Measure.integrable_toReal_rnDeriv
  have hkl_int : Integrable (fun a => klFun (μ.rnDeriv ν a).toReal) ν := by
    have hmeas : Measurable (fun a => klFun (μ.rnDeriv ν a).toReal) :=
      (continuous_klFun.measurable).comp ((Measure.measurable_rnDeriv μ ν).ennreal_toReal)
    refine (integrable_const (C * Real.exp C + 1)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [hrn_le] with a ha
    have htoReal : (μ.rnDeriv ν a).toReal ≤ Real.exp C := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top ha
      rwa [ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos C))] at this
    rw [Real.norm_of_nonneg (klFun_nonneg ENNReal.toReal_nonneg)]
    have h1 := hkl_le (μ.rnDeriv ν a).toReal ENNReal.toReal_nonneg htoReal
    have h2 : C * (μ.rnDeriv ν a).toReal ≤ C * Real.exp C :=
      mul_le_mul_of_nonneg_left htoReal hC
    linarith [ENNReal.toReal_nonneg (a := μ.rnDeriv ν a)]
  rw [klDiv_eq_lintegral_klFun_of_ac hμν]
  have hint_eq : ∫⁻ a, ENNReal.ofReal (klFun (μ.rnDeriv ν a).toReal) ∂ν =
      ENNReal.ofReal (∫ a, klFun (μ.rnDeriv ν a).toReal ∂ν) :=
    (ofReal_integral_eq_lintegral_ofReal hkl_int
      (Filter.Eventually.of_forall fun _ => klFun_nonneg ENNReal.toReal_nonneg)).symm
  rw [hint_eq]
  apply ENNReal.ofReal_le_ofReal
  have hlin_int : Integrable (fun a => C * (μ.rnDeriv ν a).toReal + 1 - (μ.rnDeriv ν a).toReal) ν :=
    ((hrn_int.const_mul C).add (integrable_const 1)).sub hrn_int
  have hmono : ∫ a, klFun (μ.rnDeriv ν a).toReal ∂ν ≤
      ∫ a, (C * (μ.rnDeriv ν a).toReal + 1 - (μ.rnDeriv ν a).toReal) ∂ν := by
    apply integral_mono_ae hkl_int hlin_int
    filter_upwards [hrn_le] with a ha
    have htoReal : (μ.rnDeriv ν a).toReal ≤ Real.exp C := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top ha
      rwa [ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos C))] at this
    exact hkl_le _ ENNReal.toReal_nonneg htoReal
  have hrn_sum : ∫ a, (μ.rnDeriv ν a).toReal ∂ν = 1 := by
    have h1 := Measure.integral_toReal_rnDeriv hμν
    simpa using h1
  have hrhs : ∫ a, (C * (μ.rnDeriv ν a).toReal + 1 - (μ.rnDeriv ν a).toReal) ∂ν = C := by
    have hint_c : Integrable (fun a => C * (μ.rnDeriv ν a).toReal) ν := hrn_int.const_mul C
    have hint_c1 : Integrable (fun a => C * (μ.rnDeriv ν a).toReal + 1) ν :=
      hint_c.add (integrable_const 1)
    rw [integral_sub hint_c1 hrn_int, integral_add hint_c (integrable_const 1),
        integral_const_mul, hrn_sum]
    simp
  linarith

/-! ### KL lower bound against a dominated density `P ≤ λ.withDensity (exp(A - B) / Z)` -/

/-- If probability measures `ν_m, P_m, λ_m` satisfy `klDiv ν_m P_m ≤ ENNReal.ofReal K`,
`P_m = λ_m.withDensity (fun V => ENNReal.ofReal (W V / Z))` with `0 < Z`, and `W V ≤ exp(A - B V)`
where `B` is measurable and bounded, then `Real.log Z - A + ∫ B ∂ν_m ≤ K`. -/
public lemma klDiv_density_lower_bound {α : Type*} [MeasurableSpace α]
    (ν_m P_m lam_m : Measure α) [IsProbabilityMeasure ν_m] [IsProbabilityMeasure P_m]
    [IsProbabilityMeasure lam_m]
    (W B : α → ℝ) (Z A K : ℝ) (hZ : 0 < Z) (hK : 0 ≤ K)
    (hB_meas : Measurable B) (hB_bdd : ∃ M : ℝ, ∀ x, |B x| ≤ M)
    (hP_eq : P_m = lam_m.withDensity (fun x => ENNReal.ofReal (W x / Z)))
    (hW_le : ∀ x, W x ≤ Real.exp (A - B x))
    (hkl : klDiv ν_m P_m ≤ ENNReal.ofReal K) :
    Real.log Z - A + ∫ x, B x ∂ν_m ≤ K := by
  have hne_top : klDiv ν_m P_m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
  rcases (klDiv_ne_top_iff).mp hne_top with ⟨hνP, hllrP_int⟩
  have htoReal_kl : ∫ x, llr ν_m P_m x ∂ν_m ≤ K := by
    have h1 := toReal_klDiv_of_measure_eq hνP (by simp : ν_m Set.univ = P_m Set.univ)
    have h2 : (klDiv ν_m P_m).toReal ≤ (ENNReal.ofReal K).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl
    rw [ENNReal.toReal_ofReal hK] at h2
    linarith
  set g : α → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (A - B x) / Z)
  have hg_meas : Measurable g :=
    ENNReal.measurable_ofReal.comp (((Real.continuous_exp.measurable.comp
      (measurable_const.sub hB_meas)).div_const Z))
  have hg_ne_zero : ∀ᵐ x ∂lam_m, g x ≠ 0 :=
    Filter.Eventually.of_forall fun x =>
      (ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) hZ)).ne'
  have hg_ne_top : ∀ᵐ x ∂lam_m, g x ≠ ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_ne_top
  set Q_m : Measure α := lam_m.withDensity g
  have hPQ : P_m ≤ Q_m := by
    rw [hP_eq]
    apply withDensity_mono
    exact Filter.Eventually.of_forall fun x =>
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hW_le x) (le_of_lt hZ))
  have hQ_fin : IsFiniteMeasure Q_m := by
    rcases hB_bdd with ⟨MB, hMB⟩
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ]
    have hle_const : ∫⁻ x in Set.univ, g x ∂lam_m ≤
        ∫⁻ _x in Set.univ, ENNReal.ofReal (Real.exp (A + MB) / Z) ∂lam_m := by
      apply lintegral_mono
      intro x
      apply ENNReal.ofReal_le_ofReal
      apply div_le_div_of_nonneg_right _ (le_of_lt hZ)
      apply Real.exp_le_exp.mpr
      have := neg_le_of_abs_le (hMB x)
      linarith
    calc ∫⁻ x in Set.univ, g x ∂lam_m
        ≤ ∫⁻ _x in Set.univ, ENNReal.ofReal (Real.exp (A + MB) / Z) ∂lam_m := hle_const
      _ = ENNReal.ofReal (Real.exp (A + MB) / Z) * lam_m Set.univ := setLIntegral_const _ _
      _ < ⊤ := by simp
  have ae_rnDeriv_ne_zero : ∀ {μ₁ μ₂ : Measure α} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂],
      μ₁ ≪ μ₂ → ∀ᵐ x ∂μ₁, μ₁.rnDeriv μ₂ x ≠ 0 := by
    intro μ₁ μ₂ _ _ h12
    rw [ae_iff]
    have hset : {a : α | ¬ μ₁.rnDeriv μ₂ a ≠ 0} = {a : α | μ₁.rnDeriv μ₂ a = 0} := by
      ext a; simp
    rw [hset]
    set s : Set α := {a : α | μ₁.rnDeriv μ₂ a = 0}
    have hs : MeasurableSet s :=
      measurableSet_eq_fun (Measure.measurable_rnDeriv μ₁ μ₂) measurable_const
    have hwd := congrArg (fun m : Measure α => m s) (Measure.withDensity_rnDeriv_eq μ₁ μ₂ h12)
    rw [← hwd, withDensity_apply _ hs]
    have hzero : ∫⁻ a in s, μ₁.rnDeriv μ₂ a ∂μ₂ = ∫⁻ _a in s, (0 : ℝ≥0∞) ∂μ₂ :=
      setLIntegral_congr_fun hs (fun a ha => ha)
    rw [hzero, lintegral_zero]
  have hνQ : ν_m ≪ Q_m := hνP.trans (Measure.absolutelyContinuous_of_le hPQ)
  have hQlam : Q_m ≪ lam_m := withDensity_absolutelyContinuous lam_m g
  have hνlam : ν_m ≪ lam_m := hνQ.trans hQlam
  have hrn_PQ : ν_m.rnDeriv Q_m ≤ᵐ[ν_m] ν_m.rnDeriv P_m := by
    have h1 : P_m.rnDeriv Q_m ≤ᵐ[Q_m] fun _ => (1 : ℝ≥0∞) :=
      Measure.rnDeriv_le_one_of_le hPQ
    have hmul : ν_m.rnDeriv Q_m =ᵐ[ν_m] fun x => ν_m.rnDeriv P_m x * P_m.rnDeriv Q_m x :=
      hνQ.ae_eq (Measure.rnDeriv_mul_rnDeriv hνP).symm
    filter_upwards [hmul, hνQ.ae_le h1] with x hx hle1
    rw [hx]
    calc ν_m.rnDeriv P_m x * P_m.rnDeriv Q_m x
        ≤ ν_m.rnDeriv P_m x * 1 := mul_le_mul' (le_refl _) hle1
      _ = ν_m.rnDeriv P_m x := mul_one _
  have hrn_Qlam : ν_m.rnDeriv Q_m =ᵐ[ν_m] fun x => (g x)⁻¹ * ν_m.rnDeriv lam_m x := by
    have h1 := Measure.rnDeriv_withDensity_right ν_m lam_m hg_meas.aemeasurable hg_ne_zero hg_ne_top
    exact hνlam.ae_eq h1
  have hllr_eq : llr ν_m Q_m =ᵐ[ν_m] fun x => llr ν_m lam_m x + (Real.log Z - A + B x) := by
    have hrn_pos_lam : ∀ᵐ x ∂ν_m, ν_m.rnDeriv lam_m x ≠ 0 := ae_rnDeriv_ne_zero hνlam
    have hrn_top_lam : ∀ᵐ x ∂ν_m, ν_m.rnDeriv lam_m x ≠ ⊤ :=
      hνlam ((Measure.rnDeriv_lt_top ν_m lam_m).mono fun _ h => h.ne)
    filter_upwards [hrn_Qlam, hrn_pos_lam, hrn_top_lam] with x hx hne0 hnetop
    simp only [llr_def]
    rw [hx, mul_comm, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (le_of_lt (div_pos (Real.exp_pos _) hZ))]
    have h1 : (ν_m.rnDeriv lam_m x).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hne0, hnetop⟩
    have h2 : (Real.exp (A - B x) / Z)⁻¹ ≠ 0 :=
      inv_ne_zero (ne_of_gt (div_pos (Real.exp_pos _) hZ))
    rw [Real.log_mul h1 h2, Real.log_inv, Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZ),
      Real.log_exp]
    ring
  have hllr_le : llr ν_m Q_m ≤ᵐ[ν_m] llr ν_m P_m := by
    have hposQ : ∀ᵐ x ∂ν_m, ν_m.rnDeriv Q_m x ≠ 0 := ae_rnDeriv_ne_zero hνQ
    have htopP : ∀ᵐ x ∂ν_m, ν_m.rnDeriv P_m x ≠ ⊤ :=
      hνP ((Measure.rnDeriv_lt_top ν_m P_m).mono fun _ h => h.ne)
    filter_upwards [hrn_PQ, hposQ, htopP] with x hle hne0 hnetop
    simp only [llr_def]
    have htopQ : ν_m.rnDeriv Q_m x ≠ ⊤ := ne_top_of_le_ne_top hnetop hle
    have hpos_r : 0 < (ν_m.rnDeriv Q_m x).toReal := ENNReal.toReal_pos hne0 htopQ
    exact Real.log_le_log hpos_r (ENNReal.toReal_mono hnetop hle)
  have hB_int : Integrable B ν_m := by
    rcases hB_bdd with ⟨MB, hMB⟩
    exact (integrable_const MB).mono' hB_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hMB x)
  have hshift_int : Integrable (fun x => Real.log Z - A + B x) ν_m :=
    (integrable_const (Real.log Z - A)).add hB_int
  have hllrlam_int : Integrable (llr ν_m lam_m) ν_m := by
    have hneg_int : Integrable (fun x => min (llr ν_m lam_m x) 0) ν_m := by
      have hmeas : Measurable (fun x => min (llr ν_m lam_m x) 0) :=
        ((Real.measurable_log.comp (Measure.measurable_rnDeriv ν_m lam_m).ennreal_toReal)).min
          measurable_const
      have hinv_int : Integrable (fun x => ((ν_m.rnDeriv lam_m x)⁻¹).toReal) ν_m := by
        have hlint : ∫⁻ x, (ν_m.rnDeriv lam_m x)⁻¹ ∂ν_m ≤ lam_m Set.univ := by
          have hstep : ∫⁻ x, (ν_m.rnDeriv lam_m x)⁻¹ ∂ν_m =
              ∫⁻ x, ν_m.rnDeriv lam_m x * (ν_m.rnDeriv lam_m x)⁻¹ ∂lam_m := by
            set f : α → ℝ≥0∞ := fun x => (ν_m.rnDeriv lam_m x)⁻¹
            have hf : AEMeasurable f lam_m := (Measure.measurable_rnDeriv ν_m lam_m).inv.aemeasurable
            have hwd := congrArg (fun m : Measure α => ∫⁻ x, f x ∂m)
              (Measure.withDensity_rnDeriv_eq ν_m lam_m hνlam)
            rw [← hwd]
            exact lintegral_withDensity_eq_lintegral_mul₀
              (Measure.measurable_rnDeriv ν_m lam_m).aemeasurable hf
          rw [hstep]
          calc ∫⁻ x, ν_m.rnDeriv lam_m x * (ν_m.rnDeriv lam_m x)⁻¹ ∂lam_m
              ≤ ∫⁻ _x, 1 ∂lam_m := by
                apply lintegral_mono
                intro x
                dsimp only
                by_cases h0 : ν_m.rnDeriv lam_m x = 0
                · simp [h0]
                · by_cases ht : ν_m.rnDeriv lam_m x = ⊤
                  · simp [ht]
                  · rw [ENNReal.mul_inv_cancel h0 ht]
            _ = lam_m Set.univ := by simp
        refine ⟨(Measure.measurable_rnDeriv ν_m lam_m).inv.ennreal_toReal.aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        calc ∫⁻ x, ‖((ν_m.rnDeriv lam_m x)⁻¹).toReal‖ₑ ∂ν_m
            ≤ ∫⁻ x, (ν_m.rnDeriv lam_m x)⁻¹ ∂ν_m := by
              apply lintegral_mono; intro x
              dsimp only
              rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
              exact ENNReal.ofReal_toReal_le
          _ ≤ lam_m Set.univ := hlint
          _ < ⊤ := measure_lt_top _ _
      refine hinv_int.mono' hmeas.aestronglyMeasurable ?_
      have hposlam : ∀ᵐ x ∂ν_m, ν_m.rnDeriv lam_m x ≠ 0 := ae_rnDeriv_ne_zero hνlam
      have htoplam : ∀ᵐ x ∂ν_m, ν_m.rnDeriv lam_m x ≠ ⊤ :=
        hνlam ((Measure.rnDeriv_lt_top ν_m lam_m).mono fun _ h => h.ne)
      filter_upwards [hposlam, htoplam] with x hne0 hnetop
      have ht_pos : 0 < (ν_m.rnDeriv lam_m x).toReal := ENNReal.toReal_pos hne0 hnetop
      have hlog_ge : -(1 / (ν_m.rnDeriv lam_m x).toReal) ≤ llr ν_m lam_m x := by
        simp only [llr_def]
        have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos)
        rw [Real.log_inv] at h1
        have : 1 / (ν_m.rnDeriv lam_m x).toReal = ((ν_m.rnDeriv lam_m x).toReal)⁻¹ := one_div _
        linarith
      rw [Real.norm_eq_abs, ENNReal.toReal_inv, abs_of_nonpos (min_le_right _ _)]
      have hmin_ge : -((ν_m.rnDeriv lam_m x).toReal)⁻¹ ≤ min (llr ν_m lam_m x) 0 := by
        apply le_min
        · rwa [one_div] at hlog_ge
        · linarith [inv_pos.mpr ht_pos]
      linarith
    have hpos_int : Integrable (fun x => max (llr ν_m lam_m x) 0) ν_m := by
      have hmeas : Measurable (fun x => max (llr ν_m lam_m x) 0) :=
        ((Real.measurable_log.comp (Measure.measurable_rnDeriv ν_m lam_m).ennreal_toReal)).max
          measurable_const
      refine ((hllrP_int.abs).add (hshift_int.abs)).mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [hllr_eq, hllr_le] with x heq hle
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      have h1 : llr ν_m lam_m x ≤ llr ν_m P_m x - (Real.log Z - A + B x) := by linarith
      have h2 : llr ν_m lam_m x ≤ |llr ν_m P_m x| + |Real.log Z - A + B x| := by
        linarith [le_abs_self (llr ν_m P_m x), neg_le_abs (Real.log Z - A + B x)]
      exact max_le h2 (add_nonneg (abs_nonneg _) (abs_nonneg _))
    have hsum_eq : llr ν_m lam_m = fun x => max (llr ν_m lam_m x) 0 + min (llr ν_m lam_m x) 0 := by
      funext x
      rcases le_total (llr ν_m lam_m x) 0 with h | h
      · rw [max_eq_right h, min_eq_left h, zero_add]
      · rw [max_eq_left h, min_eq_right h, add_zero]
    rw [hsum_eq]
    exact hpos_int.add hneg_int
  have hllrQ_int : Integrable (llr ν_m Q_m) ν_m :=
    (hllrlam_int.add hshift_int).congr hllr_eq.symm
  have hkllam_nonneg : 0 ≤ ∫ x, llr ν_m lam_m x ∂ν_m := by
    have h1 := integral_llr_add_sub_measure_univ_nonneg hνlam hllrlam_int
    have hnu : ν_m.real Set.univ = 1 := by simp [Measure.real]
    have hlu : lam_m.real Set.univ = 1 := by simp [Measure.real]
    linarith
  have hmono_int : ∫ x, llr ν_m Q_m x ∂ν_m ≤ ∫ x, llr ν_m P_m x ∂ν_m :=
    integral_mono_ae hllrQ_int hllrP_int hllr_le
  have hQ_eq : ∫ x, llr ν_m Q_m x ∂ν_m =
      (∫ x, llr ν_m lam_m x ∂ν_m) + (Real.log Z - A) + ∫ x, B x ∂ν_m := by
    rw [integral_congr_ae hllr_eq, integral_add hllrlam_int hshift_int,
      integral_add (integrable_const _) hB_int]
    simp [add_assoc]
  linarith

/-! ### Chord-distance & interaction bounds from unitarity `M.ρ_unitary` -/

private lemma frobInner_symm_aux {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner B A = frobInner A B := by
  unfold frobInner
  have h1 : (Bᴴ * A)ᴴ = Aᴴ * B := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have h2 : (Aᴴ * B).trace = star (Bᴴ * A).trace := by
    rw [← Matrix.trace_conjTranspose, h1]
  rw [h2, Complex.star_def, Complex.conj_re]

private lemma frobNormSq_nonneg_aux {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ frobNormSq A := by
  unfold frobNormSq frobInner
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  change 0 ≤ ((Aᴴ * A) i i).re
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (A j i).re, sq_nonneg (A j i).im]

public lemma chordDist_sq_eq_interaction (M : PCMGroupRep) (x y : M.G) :
    M.chordDist x y ^ 2 = 2 * (M.repDim : ℝ) - 2 * M.interaction x y := by
  unfold PCMGroupRep.chordDist PCMGroupRep.interaction
  rw [Real.sq_sqrt (frobNormSq_nonneg_aux _)]
  have hmul : (M.ρ x - M.ρ y)ᴴ * (M.ρ x - M.ρ y) =
      (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) + 1 -
      (M.ρ x)ᴴ * M.ρ y - (M.ρ y)ᴴ * M.ρ x := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      M.ρ_unitary x, M.ρ_unitary y]
    abel
  have hsym := frobInner_symm_aux (M.ρ x) (M.ρ y)
  unfold frobNormSq frobInner at hsym ⊢
  rw [hmul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_one,
    Fintype.card_fin]
  simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, hsym]
  ring

public lemma interaction_abs_le_repDim (M : PCMGroupRep) (x y : M.G) :
    |M.interaction x y| ≤ (M.repDim : ℝ) := by
  have hsub : 0 ≤ 2 * (M.repDim : ℝ) - 2 * M.interaction x y := by
    rw [← chordDist_sq_eq_interaction]
    exact sq_nonneg _
  have hadd_nn : 0 ≤ frobNormSq (M.ρ x + M.ρ y) := frobNormSq_nonneg_aux _
  have hadd_eq : frobNormSq (M.ρ x + M.ρ y) = 2 * (M.repDim : ℝ) + 2 * M.interaction x y := by
    have hmul : (M.ρ x + M.ρ y)ᴴ * (M.ρ x + M.ρ y) =
        (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) + 1 +
        (M.ρ x)ᴴ * M.ρ y + (M.ρ y)ᴴ * M.ρ x := by
      rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        M.ρ_unitary x, M.ρ_unitary y]
      abel
    have hsym := frobInner_symm_aux (M.ρ x) (M.ρ y)
    unfold PCMGroupRep.interaction frobNormSq frobInner
    unfold frobInner at hsym
    rw [hmul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_one,
      Fintype.card_fin]
    simp only [Complex.add_re, Complex.natCast_re, hsym]
    ring
  rw [abs_le]
  constructor <;> linarith

public lemma chordDist_le_two_sqrt_repDim (M : PCMGroupRep) (x y : M.G) :
    M.chordDist x y ≤ 2 * Real.sqrt (M.repDim : ℝ) := by
  have h1 := chordDist_sq_eq_interaction M x y
  have h2 := interaction_abs_le_repDim M x y
  have h3 : M.chordDist x y ^ 2 ≤ 4 * (M.repDim : ℝ) := by
    have := neg_le_of_abs_le h2
    linarith
  have h4 : (2 * Real.sqrt (M.repDim : ℝ)) ^ 2 = 4 * (M.repDim : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  have hnn : 0 ≤ M.chordDist x y := Real.sqrt_nonneg _
  nlinarith [Real.sqrt_nonneg (M.repDim : ℝ)]

public lemma chordDist_sq_le_capped (M : PCMGroupRep) (x y : M.G) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) :
    M.chordDist x y ^ 2 ≤
      (2 * Real.sqrt (M.repDim : ℝ) + 1) * t⁻¹ *
        min (M.chordDist x y ^ 2) (t * M.chordDist x y) := by
  set r := M.chordDist x y
  set D := 2 * Real.sqrt (M.repDim : ℝ) + 1
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrD : r ≤ D := by linarith [chordDist_le_two_sqrt_repDim M x y]
  have hD1 : 1 ≤ D := by linarith [Real.sqrt_nonneg (M.repDim : ℝ)]
  have htinv1 : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr ht1
  rcases le_total (r ^ 2) (t * r) with h | h
  · rw [min_eq_left h]
    have hDt : 1 ≤ D * t⁻¹ := by nlinarith
    nlinarith [sq_nonneg r]
  · rw [min_eq_right h]
    have hcancel : D * t⁻¹ * (t * r) = D * r := by
      field_simp [ne_of_gt ht]
    rw [hcancel]
    nlinarith

/-! ### Small-ball Haar normalization lower bound `log Z_m` -/

private lemma torusMaxDistId_le_iff (M : PCMGroupRep) (m : ℕ) [NeZero m] (r : ℝ)
    (V : TorusConfig M m) :
    torusMaxDistId M V ≤ r ↔ ∀ x : TorusSite m, M.chordDist (V x) 1 ≤ r := by
  unfold torusMaxDistId
  simp [Finset.sup'_le_iff]

private lemma measurable_chordDist_one (M : PCMGroupRep) :
    Measurable (fun g : M.G => M.chordDist g 1) := by
  unfold PCMGroupRep.chordDist frobNormSq frobInner
  refine Real.continuous_sqrt.measurable.comp (Complex.continuous_re.measurable.comp ?_)
  have htr : ∀ (h : M.G → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      Continuous h → Continuous (fun g => (h g).trace) := by
    intro h hh
    change Continuous (fun g => ∑ i : Fin M.repDim, h g i i)
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp hh)
  have hsub : Continuous (fun g : M.G => M.ρ g - M.ρ 1) := M.ρ_continuous.sub continuous_const
  have hct : Continuous (fun g : M.G => (M.ρ g - M.ρ 1)ᴴ) :=
    continuous_pi fun i => continuous_pi fun j =>
      continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp hsub))
  exact (htr _ (hct.matrix_mul hsub)).measurable

public lemma small_ball_logZ_lower (M : PCMGroupRep) (B : BlockClosureExternalInputs M)
    (m : ℕ) [NeZero m] (h : ℕ) (H b : ℝ)
    (hH : B.H0 ≤ H) (hb_lo : H / 2 ≤ b) (hb_hi : b ≤ 2 * H) :
    let W_m := B.terminalWeight m h H b
    let Z_m := ∫ V, W_m V ∂(M.productHaar (TorusSite m))
    let CZ : ℝ := (M.dim : ℝ) / 2 + |Real.log B.c_haar|
    0 < Z_m ∧ -(CZ * Real.log H + B.CW) * (m : ℝ) ^ 2 ≤ Real.log Z_m := by
  intro W_m Z_m CZ
  have hH8 : 8 ≤ H := le_trans B.hH0 hH
  have hH_pos : 0 < H := by linarith
  have hH_ge1 : 1 ≤ H := by linarith
  have hlogH_ge1 : 1 ≤ Real.log H := by
    have h1 : Real.exp 1 ≤ 8 := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log H := Real.log_le_log (Real.exp_pos 1) (by linarith)
  set r : ℝ := H ^ (-(1 / 2 : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hH_pos _
  have hr_le1 : r ≤ 1 := by
    dsimp only [r]
    exact Real.rpow_le_one_of_one_le_of_nonpos hH_ge1 (by norm_num)
  set S_one : Set M.G := {g : M.G | M.chordDist g 1 ≤ r}
  have hS_one_meas : MeasurableSet S_one :=
    measurableSet_le (measurable_chordDist_one M) measurable_const
  set S_box : Set (TorusConfig M m) := Set.univ.pi (fun _ : TorusSite m => S_one)
  have hS_box_meas : MeasurableSet S_box :=
    MeasurableSet.univ_pi (fun _ => hS_one_meas)
  -- Product Haar measure of the box S_box
  have hbox_meas : M.productHaar (TorusSite m) S_box =
      ∏ _x : TorusSite m, M.haarProb S_one := by
    unfold PCMGroupRep.productHaar
    exact Measure.pi_pi _ _
  have hbox_toReal : (M.productHaar (TorusSite m) S_box).toReal =
      ((M.haarProb S_one).toReal) ^ (m ^ 2) := by
    rw [hbox_meas, ENNReal.toReal_prod, Finset.prod_const, Finset.card_univ]
    have hcard : Fintype.card (TorusSite m) = m ^ 2 := by
      simp [TorusSite, Fintype.card_prod, ZMod.card, sq]
    rw [hcard]
  have hball_vol : B.c_haar * r ^ M.dim ≤ (M.haarProb S_one).toReal :=
    B.small_ball_haar_vol r hr_pos hr_le1
  have hvol_pos : 0 < B.c_haar * r ^ M.dim := mul_pos B.hc_haar (pow_pos hr_pos M.dim)
  -- On S_box, W_m V ≥ exp(-CW m²)
  have hW_lower : ∀ V ∈ S_box, Real.exp (-B.CW * (m : ℝ) ^ 2) ≤ W_m V := by
    intro V hV
    have hmax : torusMaxDistId M V ≤ r :=
      (torusMaxDistId_le_iff M m r V).mpr (fun x => hV x (Set.mem_univ x))
    have hsb := B.small_ball_cover_one m h H b V hH hb_lo hb_hi hmax
    have herr := B.error_bound m h H b V hH hb_lo hb_hi
    have herr_hi : B.retainedError m h (terminalCutoff B.P H) b V ≤ B.CR * (m : ℝ) ^ 2 := le_of_abs_le herr
    have hb_nn : 0 ≤ b := by linarith
    have hE_mul : b * B.retainedEnergy m h (terminalCutoff B.P H) V ≤
        2 * B.CE * (m : ℝ) ^ 2 := by
      have h1 : b * B.retainedEnergy m h (terminalCutoff B.P H) V ≤
          b * (B.CE * (m : ℝ) ^ 2 / H) := mul_le_mul_of_nonneg_left hsb.2 hb_nn
      have h2 : b * (B.CE * (m : ℝ) ^ 2 / H) ≤ (2 * H) * (B.CE * (m : ℝ) ^ 2 / H) := by
        apply mul_le_mul_of_nonneg_right hb_hi
        have := B.hCE; positivity
      have h3 : (2 * H) * (B.CE * (m : ℝ) ^ 2 / H) = 2 * B.CE * (m : ℝ) ^ 2 := by
        field_simp [ne_of_gt hH_pos]
      linarith
    dsimp only [W_m, BlockClosureExternalInputs.terminalWeight,
      BlockClosureExternalInputs.layerWeight, retainedDensityWeight]
    rw [hsb.1, mul_one]
    apply Real.exp_le_exp.mpr
    have hCW : B.CW = B.CR + B.CXi + 2 * B.CE + 1 := rfl
    have hCXi := B.hCXi
    nlinarith [sq_nonneg (m : ℝ)]
  -- Measurability & integrability of W_m
  have hW_meas : Measurable W_m := by
    dsimp only [W_m, BlockClosureExternalInputs.terminalWeight,
      BlockClosureExternalInputs.layerWeight, retainedDensityWeight]
    exact (Real.continuous_exp.measurable.comp
      ((measurable_const.mul (B.retainedEnergy_meas m h (terminalCutoff B.P H))).sub
        (B.retainedError_meas m h (terminalCutoff B.P H) b))).mul
      (B.retainedCover_meas m h (terminalCutoff B.P H) b)
  have hW_nonneg : ∀ V, 0 ≤ W_m V := fun V =>
    mul_nonneg (le_of_lt (Real.exp_pos _)) (B.cover_nonneg m h (terminalCutoff B.P H) b V)
  have hW_upper_const : ∀ V, W_m V ≤ Real.exp ((B.CR + B.CXi) * (m : ℝ) ^ 2) := by
    intro V
    have hE_nn : 0 ≤ B.retainedEnergy m h (terminalCutoff B.P H) V := by
      have ht_pos : 0 < terminalCutoff B.P H := by
        unfold terminalCutoff
        have : 0 < Real.log H := by linarith
        positivity
      have h1 := B.energy_lower m h (terminalCutoff B.P H) V ht_pos
      have hsum_nn : 0 ≤ torusCappedChordSum M (terminalCutoff B.P H) V := by
        unfold torusCappedChordSum
        refine Finset.sum_nonneg fun x _ => add_nonneg ?_ ?_
        · exact le_min (sq_nonneg _) (mul_nonneg (le_of_lt ht_pos) (Real.sqrt_nonneg _))
        · exact le_min (sq_nonneg _) (mul_nonneg (le_of_lt ht_pos) (Real.sqrt_nonneg _))
      have hd0 := B.hd0
      nlinarith
    have herr := B.error_bound m h H b V hH hb_lo hb_hi
    have herr_lo : -(B.CR * (m : ℝ) ^ 2) ≤ B.retainedError m h (terminalCutoff B.P H) b V :=
      neg_le_of_abs_le herr
    have hcov := B.cover_upper m h H b V hH hb_lo hb_hi
    dsimp only [W_m, BlockClosureExternalInputs.terminalWeight,
      BlockClosureExternalInputs.layerWeight, retainedDensityWeight]
    have hexp1 : Real.exp (-b * B.retainedEnergy m h (terminalCutoff B.P H) V -
        B.retainedError m h (terminalCutoff B.P H) b V) ≤ Real.exp (B.CR * (m : ℝ) ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hb_nn : 0 ≤ b := by linarith
      nlinarith
    calc Real.exp (-b * B.retainedEnergy m h (terminalCutoff B.P H) V -
            B.retainedError m h (terminalCutoff B.P H) b V) *
          B.retainedCover m h (terminalCutoff B.P H) b V
        ≤ Real.exp (B.CR * (m : ℝ) ^ 2) * Real.exp (B.CXi * (m : ℝ) ^ 2) :=
          mul_le_mul hexp1 hcov (B.cover_nonneg m h (terminalCutoff B.P H) b V)
            (le_of_lt (Real.exp_pos _))
      _ = Real.exp ((B.CR + B.CXi) * (m : ℝ) ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  have hW_int : Integrable W_m (M.productHaar (TorusSite m)) :=
    (integrable_const (Real.exp ((B.CR + B.CXi) * (m : ℝ) ^ 2))).mono'
      hW_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun V => by
        rw [Real.norm_of_nonneg (hW_nonneg V)]
        exact hW_upper_const V)
  -- Integrate indicator of S_box ≤ W_m
  have hind_le : ∀ V, S_box.indicator (fun _ => Real.exp (-B.CW * (m : ℝ) ^ 2)) V ≤ W_m V := by
    intro V
    by_cases hV : V ∈ S_box
    · rw [Set.indicator_of_mem hV]; exact hW_lower V hV
    · rw [Set.indicator_of_notMem hV]; exact hW_nonneg V
  have hind_int : Integrable (S_box.indicator (fun _ => Real.exp (-B.CW * (m : ℝ) ^ 2)))
      (M.productHaar (TorusSite m)) :=
    (integrable_const _).indicator hS_box_meas
  have hZ_ge : Real.exp (-B.CW * (m : ℝ) ^ 2) * (B.c_haar * r ^ M.dim) ^ (m ^ 2) ≤ Z_m := by
    have h1 := integral_mono hind_int hW_int hind_le
    rw [integral_indicator_const _ hS_box_meas, smul_eq_mul, Measure.real, hbox_toReal, mul_comm] at h1
    have hpow : (B.c_haar * r ^ M.dim) ^ (m ^ 2) ≤ ((M.haarProb S_one).toReal) ^ (m ^ 2) :=
      pow_le_pow_left₀ (le_of_lt hvol_pos) hball_vol _
    have h2 : Real.exp (-B.CW * (m : ℝ) ^ 2) * (B.c_haar * r ^ M.dim) ^ (m ^ 2) ≤
        Real.exp (-B.CW * (m : ℝ) ^ 2) * ((M.haarProb S_one).toReal) ^ (m ^ 2) :=
      mul_le_mul_of_nonneg_left hpow (le_of_lt (Real.exp_pos _))
    exact le_trans h2 h1
  have hlhs_pos : 0 < Real.exp (-B.CW * (m : ℝ) ^ 2) * (B.c_haar * r ^ M.dim) ^ (m ^ 2) :=
    mul_pos (Real.exp_pos _) (pow_pos hvol_pos _)
  have hZ_pos : 0 < Z_m := lt_of_lt_of_le hlhs_pos hZ_ge
  refine ⟨hZ_pos, ?_⟩
  have hlog_le := Real.log_le_log hlhs_pos hZ_ge
  rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (pow_pos hvol_pos _)),
      Real.log_exp, Real.log_pow,
      Real.log_mul (ne_of_gt B.hc_haar) (ne_of_gt (pow_pos hr_pos _)),
      Real.log_pow, Real.log_rpow hH_pos] at hlog_le
  have hlogc : -|Real.log B.c_haar| ≤ Real.log B.c_haar := neg_abs_le _
  have hm2_cast : ((m ^ 2 : ℕ) : ℝ) = (m : ℝ) ^ 2 := by push_cast; ring
  rw [hm2_cast] at hlog_le
  have hterm : -(CZ * Real.log H) ≤ Real.log B.c_haar + (M.dim : ℝ) * (-(1 / 2 : ℝ) * Real.log H) := by
    dsimp only [CZ]
    nlinarith [abs_nonneg (Real.log B.c_haar)]
  nlinarith [sq_nonneg (m : ℝ)]

/-! ### DLR boundary comparison `squareMarginal ≤ exp(12 repDim β n) • torusGibbsMeasure` -/

private lemma measurable_interaction (M : PCMGroupRep) :
    Measurable (fun p : M.G × M.G => M.interaction p.1 p.2) := by
  unfold PCMGroupRep.interaction frobInner
  refine Complex.continuous_re.measurable.comp ?_
  have htr : ∀ (h : M.G × M.G → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      Continuous h → Continuous (fun p => (h p).trace) := by
    intro h hh
    change Continuous (fun p => ∑ i : Fin M.repDim, h p i i)
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp hh)
  have h1 : Continuous (fun p : M.G × M.G => M.ρ p.1) := M.ρ_continuous.comp continuous_fst
  have h2 : Continuous (fun p : M.G × M.G => M.ρ p.2) := M.ρ_continuous.comp continuous_snd
  have hct : Continuous (fun p : M.G × M.G => (M.ρ p.1)ᴴ) :=
    continuous_pi fun i => continuous_pi fun j =>
      continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp h1))
  exact (htr _ (hct.matrix_mul h2)).measurable

private lemma measurable_chordDist_pair (M : PCMGroupRep) :
    Measurable (fun p : M.G × M.G => M.chordDist p.1 p.2) := by
  have hfun : (fun p : M.G × M.G => M.chordDist p.1 p.2) =
      fun p => Real.sqrt (2 * (M.repDim : ℝ) - 2 * M.interaction p.1 p.2) := by
    funext p
    have hsq := chordDist_sq_eq_interaction M p.1 p.2
    rw [← hsq, Real.sqrt_sq (by unfold PCMGroupRep.chordDist; exact Real.sqrt_nonneg _)]
  rw [hfun]
  exact Real.continuous_sqrt.measurable.comp
    (measurable_const.sub (measurable_const.mul (measurable_interaction M)))

private lemma measurable_uncurry_comp {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {φ : β → γ → δ} (hφ : Measurable (Function.uncurry φ))
    {f : α → β} {g : α → γ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => φ (f x) (g x)) :=
  hφ.comp (hf.prodMk hg)

private lemma measurable_interaction_of {α : Type*} [MeasurableSpace α] (M : PCMGroupRep)
    {f g : α → M.G} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => M.interaction (f x) (g x)) :=
  measurable_uncurry_comp (φ := M.interaction) (measurable_interaction M) hf hg

private lemma measurable_chordDist_of {α : Type*} [MeasurableSpace α] (M : PCMGroupRep)
    {f g : α → M.G} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => M.chordDist (f x) (g x)) :=
  measurable_uncurry_comp (φ := M.chordDist) (measurable_chordDist_pair M) hf hg

private lemma measurable_eval_torus (M : PCMGroupRep) (n : ℕ) (x : TorusSite n) :
    Measurable (fun V : TorusConfig M n => V x) :=
  measurable_pi_apply x

private lemma measurable_torusEdgeChord (M : PCMGroupRep) (n : ℕ) (x s : TorusSite n) :
    Measurable (fun V : TorusConfig M n => torusEdgeChord M V x s) := by
  unfold torusEdgeChord
  exact measurable_chordDist_of M (measurable_eval_torus M n x) (measurable_eval_torus M n (x + s))

private lemma measurable_torusSqChordEnergy (M : PCMGroupRep) (n : ℕ) [NeZero n] :
    Measurable (fun V : TorusConfig M n => torusSqChordEnergy M V) := by
  unfold torusSqChordEnergy
  exact Finset.measurable_sum _ fun x _ =>
    ((measurable_torusEdgeChord M n x (stepX n)).pow_const 2).add
      ((measurable_torusEdgeChord M n x (stepY n)).pow_const 2)

private lemma measurable_torusBoltzmannWeight (M : PCMGroupRep) (n : ℕ) [NeZero n] (β : ℝ) :
    Measurable (torusBoltzmannWeight M n β) :=
  Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_torusSqChordEnergy M n))

private lemma torusSqChordEnergy_bounds (M : PCMGroupRep) (n : ℕ) [NeZero n]
    (V : TorusConfig M n) :
    0 ≤ torusSqChordEnergy M V ∧ torusSqChordEnergy M V ≤ 8 * (n : ℝ) ^ 2 * (M.repDim : ℝ) := by
  constructor
  · unfold torusSqChordEnergy
    exact Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  · unfold torusSqChordEnergy torusEdgeChord
    have hterm : ∀ x : TorusSite n,
        M.chordDist (V x) (V (x + stepX n)) ^ 2 + M.chordDist (V x) (V (x + stepY n)) ^ 2 ≤
          8 * (M.repDim : ℝ) := by
      intro x
      have h1 := chordDist_sq_eq_interaction M (V x) (V (x + stepX n))
      have h2 := chordDist_sq_eq_interaction M (V x) (V (x + stepY n))
      have h3 := neg_le_of_abs_le (interaction_abs_le_repDim M (V x) (V (x + stepX n)))
      have h4 := neg_le_of_abs_le (interaction_abs_le_repDim M (V x) (V (x + stepY n)))
      linarith
    calc ∑ x : TorusSite n,
            (M.chordDist (V x) (V (x + stepX n)) ^ 2 + M.chordDist (V x) (V (x + stepY n)) ^ 2)
        ≤ ∑ _x : TorusSite n, (8 * (M.repDim : ℝ)) := Finset.sum_le_sum fun x _ => hterm x
      _ = (Fintype.card (TorusSite n) : ℝ) * (8 * (M.repDim : ℝ)) := by simp
      _ = 8 * (n : ℝ) ^ 2 * (M.repDim : ℝ) := by
          have hcard : Fintype.card (TorusSite n) = n ^ 2 := by
            simp [TorusSite, Fintype.card_prod, ZMod.card, sq]
          rw [hcard]; push_cast; ring

public lemma torusZ_pos (M : PCMGroupRep) (n : ℕ) [NeZero n] {β : ℝ} (hβ : 0 ≤ β) :
    0 < torusZ M n β := by
  unfold torusZ
  have hlo : ∀ V : TorusConfig M n,
      Real.exp (-(4 * β * (n : ℝ) ^ 2 * (M.repDim : ℝ))) ≤ torusBoltzmannWeight M n β V := by
    intro V
    unfold torusBoltzmannWeight
    apply Real.exp_le_exp.mpr
    have hb := (torusSqChordEnergy_bounds M n V).2
    nlinarith
  have hhi : ∀ V : TorusConfig M n, torusBoltzmannWeight M n β V ≤ 1 := by
    intro V
    unfold torusBoltzmannWeight
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hb := (torusSqChordEnergy_bounds M n V).1
    nlinarith
  have hint : Integrable (torusBoltzmannWeight M n β) (M.productHaar (TorusSite n)) :=
    (integrable_const 1).mono' (measurable_torusBoltzmannWeight M n β).aestronglyMeasurable
      (Filter.Eventually.of_forall fun V => by
        rw [Real.norm_of_nonneg (by unfold torusBoltzmannWeight; exact le_of_lt (Real.exp_pos _))]
        exact hhi V)
  have hmono := integral_mono (integrable_const _) hint hlo
  simp only [integral_const, probReal_univ, one_smul] at hmono
  exact lt_of_lt_of_le (Real.exp_pos _) hmono

public lemma torusGibbsMeasure_isProb (M : PCMGroupRep) (n : ℕ) [NeZero n] {β : ℝ} (hβ : 0 ≤ β) :
    IsProbabilityMeasure (torusGibbsMeasure M n β) := by
  refine ⟨?_⟩
  unfold torusGibbsMeasure
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hZ := torusZ_pos M n hβ
  have hhi : ∀ V : TorusConfig M n, torusBoltzmannWeight M n β V ≤ 1 := fun V => by
    unfold torusBoltzmannWeight
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hb := (torusSqChordEnergy_bounds M n V).1
    nlinarith
  have hint : Integrable (fun V => torusBoltzmannWeight M n β V / torusZ M n β)
      (M.productHaar (TorusSite n)) :=
    ((integrable_const 1).mono' (measurable_torusBoltzmannWeight M n β).aestronglyMeasurable
      (Filter.Eventually.of_forall fun V => by
        rw [Real.norm_of_nonneg (by unfold torusBoltzmannWeight; exact le_of_lt (Real.exp_pos _))]
        exact hhi V)).div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun V => div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hZ)),
    integral_div]
  change ENNReal.ofReal (torusZ M n β / torusZ M n β) = 1
  rw [div_self (ne_of_gt hZ), ENNReal.ofReal_one]

private lemma measurable_restrictToTorus (M : PCMGroupRep) (n : ℕ) :
    Measurable (restrictToTorus M n) :=
  measurable_pi_iff.mpr fun x => measurable_pi_apply ((x.1.val : ℤ), (x.2.val : ℤ))

private def squareSites (n : ℕ) : Finset LatticeSite :=
  ((Finset.range n) ×ˢ (Finset.range n)).image (fun p => ((p.1 : ℤ), (p.2 : ℤ)))

private lemma mem_squareSites {n : ℕ} {x : LatticeSite} :
    x ∈ squareSites n ↔ 0 ≤ x.1 ∧ x.1 < (n : ℤ) ∧ 0 ≤ x.2 ∧ x.2 < (n : ℤ) := by
  unfold squareSites
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, h⟩
    cases h
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨x.1.toNat, x.2.toNat, ⟨by omega, by omega⟩, ?_⟩
    ext <;> dsimp only <;> omega

private lemma dlrSubgraph_unpinned_eq {M : PCMGroupRep} {β : ℝ} (hβ : 0 ≤ β)
    (Λ : Finset LatticeSite) (ω : LatticeConfig M.G) :
    (dlrSubgraph M hβ Λ ω).unpinned = Λ := by
  ext x
  simp only [FiniteSubgraphData.unpinned, dlrSubgraph, Finset.mem_sdiff, Finset.mem_union,
    latticeBoundary]
  tauto

private def torusEquivUnpinned (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β)
    (n : ℕ) [NeZero n] (ω : LatticeConfig M.G) :
    TorusSite n ≃ {x // x ∈ (dlrSubgraph M hβ (squareSites n) ω).unpinned} where
  toFun x := ⟨((x.1.val : ℤ), (x.2.val : ℤ)), by
    rw [dlrSubgraph_unpinned_eq, mem_squareSites]
    refine ⟨Nat.cast_nonneg _, ?_, Nat.cast_nonneg _, ?_⟩
    · dsimp only; exact_mod_cast ZMod.val_lt x.1
    · dsimp only; exact_mod_cast ZMod.val_lt x.2⟩
  invFun y := ((y.1.1.toNat : ZMod n), (y.1.2.toNat : ZMod n))
  left_inv x := by
    ext
    · dsimp only; rw [Int.toNat_natCast, ZMod.natCast_zmod_val]
    · dsimp only; rw [Int.toNat_natCast, ZMod.natCast_zmod_val]
  right_inv y := by
    have hy : y.1 ∈ squareSites n :=
      (Finset.ext_iff.mp (dlrSubgraph_unpinned_eq hβ (squareSites n) ω) y.1).mp y.2
    rw [mem_squareSites] at hy
    apply Subtype.ext
    ext
    · dsimp only
      have hlt : y.1.1.toNat < n := by omega
      rw [ZMod.val_natCast_of_lt hlt]
      omega
    · dsimp only
      have hlt : y.1.2.toNat < n := by omega
      rw [ZMod.val_natCast_of_lt hlt]
      omega

private lemma torus_energy_comparison (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β)
    (n : ℕ) [NeZero n] (ω : LatticeConfig M.G) :
    ∃ C_const : ℝ, ∀ V : TorusConfig M n,
      let G_sub := dlrSubgraph M hβ (squareSites n) ω
      let e := torusEquivUnpinned M hβ n ω
      let η := Equiv.piCongrLeft (fun _ => M.G) e V
      Real.exp (C_const - 6 * (M.repDim : ℝ) * β * (n : ℝ)) * torusBoltzmannWeight M n β V ≤
        finVolBoltzmann M G_sub η ∧
      finVolBoltzmann M G_sub η ≤
        Real.exp (C_const + 6 * (M.repDim : ℝ) * β * (n : ℝ)) * torusBoltzmannWeight M n β V := by
  classical
  set Λ := squareSites n
  set bdyΛ := latticeBoundary Λ
  set G_sub := dlrSubgraph M hβ Λ ω
  set e := torusEquivUnpinned M hβ n ω
  have hdisj : Disjoint Λ bdyΛ := Finset.disjoint_sdiff
  have hunp : G_sub.unpinned = Λ := dlrSubgraph_unpinned_eq hβ Λ ω
  set E_bdy : ℝ :=
    ∑ x ∈ bdyΛ,
      ((if (x.1 + 1, x.2) ∈ bdyΛ then β * M.interaction (ω x) (ω (x.1 + 1, x.2)) else 0) +
       (if (x.1, x.2 + 1) ∈ bdyΛ then β * M.interaction (ω x) (ω (x.1, x.2 + 1)) else 0))
  refine ⟨E_bdy + 2 * (n : ℝ) ^ 2 * (M.repDim : ℝ) * β, fun V => ?_⟩
  set η := Equiv.piCongrLeft (fun _ => M.G) e V
  set ω' := G_sub.extendConfig η
  have hω'_in : ∀ x : TorusSite n, ω' ((x.1.val : ℤ), (x.2.val : ℤ)) = V x := by
    intro x
    dsimp only [ω', FiniteSubgraphData.extendConfig]
    have hx : ((x.1.val : ℤ), (x.2.val : ℤ)) ∈ G_sub.unpinned := (e x).2
    simp only [hx, ↓reduceDIte]
    have heq : (⟨((x.1.val : ℤ), (x.2.val : ℤ)), hx⟩ : {y // y ∈ G_sub.unpinned}) = e x := rfl
    rw [heq]
    dsimp only [η]
    exact Equiv.piCongrLeft_apply_apply (fun _ => M.G) e V x
  have hω'_out : ∀ x : LatticeSite, x ∉ Λ → ω' x = ω x := by
    intro x hx
    have hx' : x ∉ G_sub.unpinned := by rwa [hunp]
    dsimp only [ω', FiniteSubgraphData.extendConfig]
    simp only [hx', ↓reduceDIte]
    rfl
  -- Step 1: Rewrite torus exponent using chordDist_sq_eq_interaction
  have htorus_exp :
      -(β / 2) * torusSqChordEnergy M V =
        -(2 * (n : ℝ) ^ 2 * (M.repDim : ℝ) * β) +
          ∑ x : TorusSite n,
            (β * M.interaction (V x) (V (x + stepX n)) +
             β * M.interaction (V x) (V (x + stepY n))) := by
    unfold torusSqChordEnergy torusEdgeChord
    have hpt : ∀ x : TorusSite n,
        -(β / 2) * (M.chordDist (V x) (V (x + stepX n)) ^ 2 +
            M.chordDist (V x) (V (x + stepY n)) ^ 2) =
          -(2 * (M.repDim : ℝ) * β) +
            (β * M.interaction (V x) (V (x + stepX n)) +
             β * M.interaction (V x) (V (x + stepY n))) := by
      intro x
      rw [chordDist_sq_eq_interaction, chordDist_sq_eq_interaction]
      ring
    rw [Finset.mul_sum]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : Fintype.card (TorusSite n) = n ^ 2 := by
      simp [TorusSite, Fintype.card_prod, ZMod.card, sq]
    rw [hcard]; push_cast; ring
  -- Step 2: Split finVolBoltzmann exponent into Λ and ∂Λ
  set f_dlr : LatticeSite → ℝ := fun x =>
    (if (x.1 + 1, x.2) ∈ G_sub.sites then β * M.interaction (ω' x) (ω' (x.1 + 1, x.2)) else 0) +
    (if (x.1, x.2 + 1) ∈ G_sub.sites then β * M.interaction (ω' x) (ω' (x.1, x.2 + 1)) else 0)
  have hdlr_split : ∑ x ∈ G_sub.sites, f_dlr x =
      (∑ x ∈ Λ, f_dlr x) + (∑ x ∈ bdyΛ, f_dlr x) :=
    Finset.sum_union hdisj
  -- Reindex ∑ x ∈ Λ, f_dlr x over TorusSite n
  have hΛ_sum : ∑ x ∈ Λ, f_dlr x =
      ∑ x : TorusSite n, f_dlr ((x.1.val : ℤ), (x.2.val : ℤ)) := by
    symm
    refine Finset.sum_nbij (fun x : TorusSite n => ((x.1.val : ℤ), (x.2.val : ℤ))) ?_ ?_ ?_ ?_
    · intro x _
      rw [← hunp]; exact (e x).2
    · intro x₁ _ x₂ _ h
      have h1 : e x₁ = e x₂ := Subtype.ext h
      exact e.injective h1
    · intro y hy
      have hy' : y ∈ G_sub.unpinned := by rwa [hunp]
      refine ⟨e.symm ⟨y, hy'⟩, Finset.mem_univ _, ?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy'⟩)
    · intro _ _; rfl
  -- Compare interior Λ terms against torus sum
  have hdiff_Λ :
      |(∑ x : TorusSite n, f_dlr ((x.1.val : ℤ), (x.2.val : ℤ))) -
       (∑ x : TorusSite n,
          (β * M.interaction (V x) (V (x + stepX n)) +
           β * M.interaction (V x) (V (x + stepY n))))| ≤
      4 * (M.repDim : ℝ) * β * (n : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    have hsplit_xy :
        ∑ x : TorusSite n,
          (f_dlr ((x.1.val : ℤ), (x.2.val : ℤ)) -
            (β * M.interaction (V x) (V (x + stepX n)) +
             β * M.interaction (V x) (V (x + stepY n)))) =
        (∑ x : TorusSite n,
          ((if ((x.1.val : ℤ) + 1, (x.2.val : ℤ)) ∈ G_sub.sites then
              β * M.interaction (ω' ((x.1.val : ℤ), (x.2.val : ℤ)))
                (ω' ((x.1.val : ℤ) + 1, (x.2.val : ℤ))) else 0) -
            β * M.interaction (V x) (V (x + stepX n)))) +
        (∑ x : TorusSite n,
          ((if ((x.1.val : ℤ), (x.2.val : ℤ) + 1) ∈ G_sub.sites then
              β * M.interaction (ω' ((x.1.val : ℤ), (x.2.val : ℤ)))
                (ω' ((x.1.val : ℤ), (x.2.val : ℤ) + 1)) else 0) -
            β * M.interaction (V x) (V (x + stepY n)))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [f_dlr]; ring
    rw [hsplit_xy]
    -- Bound X-part: vanishes whenever x.1.val + 1 < n
    have hX_part :
        |∑ x : TorusSite n,
          ((if ((x.1.val : ℤ) + 1, (x.2.val : ℤ)) ∈ G_sub.sites then
              β * M.interaction (ω' ((x.1.val : ℤ), (x.2.val : ℤ)))
                (ω' ((x.1.val : ℤ) + 1, (x.2.val : ℤ))) else 0) -
            β * M.interaction (V x) (V (x + stepX n)))| ≤
        2 * (M.repDim : ℝ) * β * (n : ℝ) := by
      set B_X : Finset (TorusSite n) := Finset.univ.filter (fun x : TorusSite n => ¬ x.1.val + 1 < n)
      have hzero : ∀ x ∈ Finset.univ, x ∉ B_X →
          (if ((x.1.val : ℤ) + 1, (x.2.val : ℤ)) ∈ G_sub.sites then
              β * M.interaction (ω' ((x.1.val : ℤ), (x.2.val : ℤ)))
                (ω' ((x.1.val : ℤ) + 1, (x.2.val : ℤ))) else 0) -
            β * M.interaction (V x) (V (x + stepX n)) = 0 := by
        intro x _ hx
        simp only [B_X, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
        have hmemΛ : ((x.1.val : ℤ) + 1, (x.2.val : ℤ)) ∈ Λ := by
          rw [mem_squareSites]
          refine ⟨by omega, by omega, Nat.cast_nonneg _, ?_⟩
          dsimp only; exact_mod_cast ZMod.val_lt x.2
        have hmemS : ((x.1.val : ℤ) + 1, (x.2.val : ℤ)) ∈ G_sub.sites :=
          Finset.mem_union_left bdyΛ hmemΛ
        simp only [hmemS, ↓reduceIte, hω'_in x]
        have hstep : ((x + stepX n).1.val : ℤ) = (x.1.val : ℤ) + 1 ∧
            ((x + stepX n).2.val : ℤ) = (x.2.val : ℤ) := by
          constructor
          · dsimp only [stepX, Prod.fst_add]
            have h1 : (x.1 + (1 : ZMod n)).val = ((x.1.val + 1 : ℕ) : ZMod n).val := by
              congr 1; push_cast; rw [ZMod.natCast_zmod_val]
            rw [h1, ZMod.val_natCast_of_lt hx]
            push_cast; rfl
          · dsimp only [stepX, Prod.snd_add]; simp
        have hnxt : ω' ((x.1.val : ℤ) + 1, (x.2.val : ℤ)) = V (x + stepX n) := by
          rw [← hstep.1, ← hstep.2]; exact hω'_in (x + stepX n)
        rw [hnxt, sub_self]
      rw [← Finset.sum_subset (Finset.subset_univ B_X) hzero]
      have hcard_BX : B_X.card ≤ n := by
        have hsub : B_X ⊆ Finset.univ.image (fun y : ZMod n => (((n - 1 : ℕ) : ZMod n), y)) := by
          intro x hx
          simp only [B_X, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hlt := ZMod.val_lt x.1
          have hval : x.1.val = n - 1 := by omega
          refine Finset.mem_image.mpr ⟨x.2, Finset.mem_univ _, ?_⟩
          ext
          · dsimp only; rw [← hval, ZMod.natCast_zmod_val]
          · rfl
        calc B_X.card ≤ (Finset.univ.image (fun y : ZMod n => (((n - 1 : ℕ) : ZMod n), y))).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.univ : Finset (ZMod n)).card := Finset.card_image_le
          _ = n := by simp [ZMod.card]
      calc |∑ x ∈ B_X, _|
          ≤ ∑ x ∈ B_X, |(if ((x.1.val : ℤ) + 1, (x.2.val : ℤ)) ∈ G_sub.sites then
              β * M.interaction (ω' ((x.1.val : ℤ), (x.2.val : ℤ)))
                (ω' ((x.1.val : ℤ) + 1, (x.2.val : ℤ))) else 0) -
            β * M.interaction (V x) (V (x + stepX n))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x ∈ B_X, (2 * (M.repDim : ℝ) * β) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have h2 := interaction_abs_le_repDim M (V x) (V (x + stepX n))
            have h1 : |if ((x.1.val : ℤ) + 1, (x.2.val : ℤ)) ∈ G_sub.sites then
                β * M.interaction (ω' ((x.1.val : ℤ), (x.2.val : ℤ)))
                  (ω' ((x.1.val : ℤ) + 1, (x.2.val : ℤ))) else 0| ≤ (M.repDim : ℝ) * β := by
              split_ifs
              · rw [abs_mul, abs_of_nonneg hβ]
                have := interaction_abs_le_repDim M (ω' ((x.1.val : ℤ), (x.2.val : ℤ)))
                  (ω' ((x.1.val : ℤ) + 1, (x.2.val : ℤ)))
                nlinarith
              · rw [abs_zero]; positivity
            have h2' : |β * M.interaction (V x) (V (x + stepX n))| ≤ (M.repDim : ℝ) * β := by
              rw [abs_mul, abs_of_nonneg hβ]; nlinarith
            have htri := abs_sub_le
              (if ((x.1.val : ℤ) + 1, (x.2.val : ℤ)) ∈ G_sub.sites then
                β * M.interaction (ω' ((x.1.val : ℤ), (x.2.val : ℤ)))
                  (ω' ((x.1.val : ℤ) + 1, (x.2.val : ℤ))) else 0)
              0 (β * M.interaction (V x) (V (x + stepX n)))
            simp only [sub_zero, zero_sub, abs_neg] at htri
            linarith
        _ = (B_X.card : ℝ) * (2 * (M.repDim : ℝ) * β) := by simp
        _ ≤ (n : ℝ) * (2 * (M.repDim : ℝ) * β) := by
            apply mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_BX) (by positivity)
        _ = 2 * (M.repDim : ℝ) * β * (n : ℝ) := by ring
    -- Bound Y-part symmetrically
    have hY_part :
        |∑ x : TorusSite n,
          ((if ((x.1.val : ℤ), (x.2.val : ℤ) + 1) ∈ G_sub.sites then
              β * M.interaction (ω' ((x.1.val : ℤ), (x.2.val : ℤ)))
                (ω' ((x.1.val : ℤ), (x.2.val : ℤ) + 1)) else 0) -
            β * M.interaction (V x) (V (x + stepY n)))| ≤
        2 * (M.repDim : ℝ) * β * (n : ℝ) := by
      set B_Y : Finset (TorusSite n) := Finset.univ.filter (fun x : TorusSite n => ¬ x.2.val + 1 < n)
      have hzero : ∀ x ∈ Finset.univ, x ∉ B_Y →
          (if ((x.1.val : ℤ), (x.2.val : ℤ) + 1) ∈ G_sub.sites then
              β * M.interaction (ω' ((x.1.val : ℤ), (x.2.val : ℤ)))
                (ω' ((x.1.val : ℤ), (x.2.val : ℤ) + 1)) else 0) -
            β * M.interaction (V x) (V (x + stepY n)) = 0 := by
        intro x _ hx
        simp only [B_Y, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
        have hmemΛ : ((x.1.val : ℤ), (x.2.val : ℤ) + 1) ∈ Λ := by
          rw [mem_squareSites]
          refine ⟨Nat.cast_nonneg _, ?_, by omega, by omega⟩
          dsimp only; exact_mod_cast ZMod.val_lt x.1
        have hmemS : ((x.1.val : ℤ), (x.2.val : ℤ) + 1) ∈ G_sub.sites :=
          Finset.mem_union_left bdyΛ hmemΛ
        simp only [hmemS, ↓reduceIte, hω'_in x]
        have hstep : ((x + stepY n).1.val : ℤ) = (x.1.val : ℤ) ∧
            ((x + stepY n).2.val : ℤ) = (x.2.val : ℤ) + 1 := by
          constructor
          · dsimp only [stepY, Prod.fst_add]; simp
          · dsimp only [stepY, Prod.snd_add]
            have h1 : (x.2 + (1 : ZMod n)).val = ((x.2.val + 1 : ℕ) : ZMod n).val := by
              congr 1; push_cast; rw [ZMod.natCast_zmod_val]
            rw [h1, ZMod.val_natCast_of_lt hx]
            push_cast; rfl
        have hnxt : ω' ((x.1.val : ℤ), (x.2.val : ℤ) + 1) = V (x + stepY n) := by
          rw [← hstep.1, ← hstep.2]; exact hω'_in (x + stepY n)
        rw [hnxt, sub_self]
      rw [← Finset.sum_subset (Finset.subset_univ B_Y) hzero]
      have hcard_BY : B_Y.card ≤ n := by
        have hsub : B_Y ⊆ Finset.univ.image (fun x : ZMod n => (x, ((n - 1 : ℕ) : ZMod n))) := by
          intro x hx
          simp only [B_Y, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hlt := ZMod.val_lt x.2
          have hval : x.2.val = n - 1 := by omega
          refine Finset.mem_image.mpr ⟨x.1, Finset.mem_univ _, ?_⟩
          ext
          · rfl
          · dsimp only; rw [← hval, ZMod.natCast_zmod_val]
        calc B_Y.card ≤ (Finset.univ.image (fun x : ZMod n => (x, ((n - 1 : ℕ) : ZMod n)))).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.univ : Finset (ZMod n)).card := Finset.card_image_le
          _ = n := by simp [ZMod.card]
      calc |∑ x ∈ B_Y, _|
          ≤ ∑ x ∈ B_Y, |(if ((x.1.val : ℤ), (x.2.val : ℤ) + 1) ∈ G_sub.sites then
              β * M.interaction (ω' ((x.1.val : ℤ), (x.2.val : ℤ)))
                (ω' ((x.1.val : ℤ), (x.2.val : ℤ) + 1)) else 0) -
            β * M.interaction (V x) (V (x + stepY n))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x ∈ B_Y, (2 * (M.repDim : ℝ) * β) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have h2 := interaction_abs_le_repDim M (V x) (V (x + stepY n))
            have h1 : |if ((x.1.val : ℤ), (x.2.val : ℤ) + 1) ∈ G_sub.sites then
                β * M.interaction (ω' ((x.1.val : ℤ), (x.2.val : ℤ)))
                  (ω' ((x.1.val : ℤ), (x.2.val : ℤ) + 1)) else 0| ≤ (M.repDim : ℝ) * β := by
              split_ifs
              · rw [abs_mul, abs_of_nonneg hβ]
                have := interaction_abs_le_repDim M (ω' ((x.1.val : ℤ), (x.2.val : ℤ)))
                  (ω' ((x.1.val : ℤ), (x.2.val : ℤ) + 1))
                nlinarith
              · rw [abs_zero]; positivity
            have h2' : |β * M.interaction (V x) (V (x + stepY n))| ≤ (M.repDim : ℝ) * β := by
              rw [abs_mul, abs_of_nonneg hβ]; nlinarith
            have htri := abs_sub_le
              (if ((x.1.val : ℤ), (x.2.val : ℤ) + 1) ∈ G_sub.sites then
                β * M.interaction (ω' ((x.1.val : ℤ), (x.2.val : ℤ)))
                  (ω' ((x.1.val : ℤ), (x.2.val : ℤ) + 1)) else 0)
              0 (β * M.interaction (V x) (V (x + stepY n)))
            simp only [sub_zero, zero_sub, abs_neg] at htri
            linarith
        _ = (B_Y.card : ℝ) * (2 * (M.repDim : ℝ) * β) := by simp
        _ ≤ (n : ℝ) * (2 * (M.repDim : ℝ) * β) := by
            apply mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_BY) (by positivity)
        _ = 2 * (M.repDim : ℝ) * β * (n : ℝ) := by ring
    linarith [abs_add_le
      (∑ x : TorusSite n,
        ((if ((x.1.val : ℤ) + 1, (x.2.val : ℤ)) ∈ G_sub.sites then
            β * M.interaction (ω' ((x.1.val : ℤ), (x.2.val : ℤ)))
              (ω' ((x.1.val : ℤ) + 1, (x.2.val : ℤ))) else 0) -
          β * M.interaction (V x) (V (x + stepX n))))
      (∑ x : TorusSite n,
        ((if ((x.1.val : ℤ), (x.2.val : ℤ) + 1) ∈ G_sub.sites then
            β * M.interaction (ω' ((x.1.val : ℤ), (x.2.val : ℤ)))
              (ω' ((x.1.val : ℤ), (x.2.val : ℤ) + 1)) else 0) -
          β * M.interaction (V x) (V (x + stepY n))))]
  -- Compare boundary bdyΛ sum against E_bdy
  have hdiff_bdy : |(∑ x ∈ bdyΛ, f_dlr x) - E_bdy| ≤ 2 * (M.repDim : ℝ) * β * (n : ℝ) := by
    dsimp only [E_bdy]
    rw [← Finset.sum_sub_distrib]
    have hsplit :
        ∑ x ∈ bdyΛ, (f_dlr x -
          ((if (x.1 + 1, x.2) ∈ bdyΛ then β * M.interaction (ω x) (ω (x.1 + 1, x.2)) else 0) +
           (if (x.1, x.2 + 1) ∈ bdyΛ then β * M.interaction (ω x) (ω (x.1, x.2 + 1)) else 0))) =
        (∑ x ∈ bdyΛ,
          ((if (x.1 + 1, x.2) ∈ G_sub.sites then β * M.interaction (ω' x) (ω' (x.1 + 1, x.2)) else 0) -
           (if (x.1 + 1, x.2) ∈ bdyΛ then β * M.interaction (ω x) (ω (x.1 + 1, x.2)) else 0))) +
        (∑ x ∈ bdyΛ,
          ((if (x.1, x.2 + 1) ∈ G_sub.sites then β * M.interaction (ω' x) (ω' (x.1, x.2 + 1)) else 0) -
           (if (x.1, x.2 + 1) ∈ bdyΛ then β * M.interaction (ω x) (ω (x.1, x.2 + 1)) else 0))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [f_dlr]; ring
    rw [hsplit]
    have hEX :
        |∑ x ∈ bdyΛ,
          ((if (x.1 + 1, x.2) ∈ G_sub.sites then β * M.interaction (ω' x) (ω' (x.1 + 1, x.2)) else 0) -
           (if (x.1 + 1, x.2) ∈ bdyΛ then β * M.interaction (ω x) (ω (x.1 + 1, x.2)) else 0))| ≤
        (M.repDim : ℝ) * β * (n : ℝ) := by
      set E_X : Finset LatticeSite := bdyΛ.filter (fun x => (x.1 + 1, x.2) ∈ Λ)
      have hzero : ∀ x ∈ bdyΛ, x ∉ E_X →
          (if (x.1 + 1, x.2) ∈ G_sub.sites then β * M.interaction (ω' x) (ω' (x.1 + 1, x.2)) else 0) -
          (if (x.1 + 1, x.2) ∈ bdyΛ then β * M.interaction (ω x) (ω (x.1 + 1, x.2)) else 0) = 0 := by
        intro x hx hxE
        have hx_notΛ : x ∉ Λ := (Finset.mem_sdiff.mp hx).2
        have hy_notΛ : (x.1 + 1, x.2) ∉ Λ := by
          intro hmem; exact hxE (Finset.mem_filter.mpr ⟨hx, hmem⟩)
        have hmem_iff : (x.1 + 1, x.2) ∈ G_sub.sites ↔ (x.1 + 1, x.2) ∈ bdyΛ := by
          change (x.1 + 1, x.2) ∈ Λ ∪ bdyΛ ↔ _
          simp [hy_notΛ]
        rw [hω'_out x hx_notΛ, hω'_out (x.1 + 1, x.2) hy_notΛ]
        by_cases hy : (x.1 + 1, x.2) ∈ bdyΛ
        · have hyS := hmem_iff.mpr hy; simp [hy, hyS]
        · have hyS := mt hmem_iff.mp hy; simp [hy, hyS]
      rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero]
      have hcard_EX : E_X.card ≤ n := by
        have hsub : E_X ⊆ (Finset.range n).image (fun j : ℕ => ((-1 : ℤ), (j : ℤ))) := by
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxB, hyΛ⟩
          have hx_notΛ : x ∉ Λ := (Finset.mem_sdiff.mp hxB).2
          rw [mem_squareSites] at hyΛ hx_notΛ
          have hx1 : x.1 = -1 := by omega
          refine Finset.mem_image.mpr ⟨x.2.toNat, Finset.mem_range.mpr (by omega), ?_⟩
          ext <;> dsimp only <;> omega
        calc E_X.card ≤ ((Finset.range n).image (fun j : ℕ => ((-1 : ℤ), (j : ℤ)))).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.range n).card := Finset.card_image_le
          _ = n := Finset.card_range n
      calc |∑ x ∈ E_X, _|
          ≤ ∑ x ∈ E_X, |(if (x.1 + 1, x.2) ∈ G_sub.sites then β * M.interaction (ω' x) (ω' (x.1 + 1, x.2)) else 0) -
              (if (x.1 + 1, x.2) ∈ bdyΛ then β * M.interaction (ω x) (ω (x.1 + 1, x.2)) else 0)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x ∈ E_X, ((M.repDim : ℝ) * β) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hyΛ : (x.1 + 1, x.2) ∈ Λ := (Finset.mem_filter.mp hx).2
            have hy_notB : (x.1 + 1, x.2) ∉ bdyΛ := Finset.disjoint_left.mp hdisj hyΛ
            have hyS : (x.1 + 1, x.2) ∈ G_sub.sites := Finset.mem_union_left bdyΛ hyΛ
            simp only [hyS, hy_notB, ↓reduceIte, sub_zero, abs_mul, abs_of_nonneg hβ]
            have := interaction_abs_le_repDim M (ω' x) (ω' (x.1 + 1, x.2))
            nlinarith
        _ = (E_X.card : ℝ) * ((M.repDim : ℝ) * β) := by simp
        _ ≤ (n : ℝ) * ((M.repDim : ℝ) * β) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_EX) (by positivity)
        _ = (M.repDim : ℝ) * β * (n : ℝ) := by ring
    have hEY :
        |∑ x ∈ bdyΛ,
          ((if (x.1, x.2 + 1) ∈ G_sub.sites then β * M.interaction (ω' x) (ω' (x.1, x.2 + 1)) else 0) -
           (if (x.1, x.2 + 1) ∈ bdyΛ then β * M.interaction (ω x) (ω (x.1, x.2 + 1)) else 0))| ≤
        (M.repDim : ℝ) * β * (n : ℝ) := by
      set E_Y : Finset LatticeSite := bdyΛ.filter (fun x => (x.1, x.2 + 1) ∈ Λ)
      have hzero : ∀ x ∈ bdyΛ, x ∉ E_Y →
          (if (x.1, x.2 + 1) ∈ G_sub.sites then β * M.interaction (ω' x) (ω' (x.1, x.2 + 1)) else 0) -
          (if (x.1, x.2 + 1) ∈ bdyΛ then β * M.interaction (ω x) (ω (x.1, x.2 + 1)) else 0) = 0 := by
        intro x hx hxE
        have hx_notΛ : x ∉ Λ := (Finset.mem_sdiff.mp hx).2
        have hy_notΛ : (x.1, x.2 + 1) ∉ Λ := by
          intro hmem; exact hxE (Finset.mem_filter.mpr ⟨hx, hmem⟩)
        have hmem_iff : (x.1, x.2 + 1) ∈ G_sub.sites ↔ (x.1, x.2 + 1) ∈ bdyΛ := by
          change (x.1, x.2 + 1) ∈ Λ ∪ bdyΛ ↔ _
          simp [hy_notΛ]
        rw [hω'_out x hx_notΛ, hω'_out (x.1, x.2 + 1) hy_notΛ]
        by_cases hy : (x.1, x.2 + 1) ∈ bdyΛ
        · have hyS := hmem_iff.mpr hy; simp [hy, hyS]
        · have hyS := mt hmem_iff.mp hy; simp [hy, hyS]
      rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero]
      have hcard_EY : E_Y.card ≤ n := by
        have hsub : E_Y ⊆ (Finset.range n).image (fun i : ℕ => ((i : ℤ), (-1 : ℤ))) := by
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxB, hyΛ⟩
          have hx_notΛ : x ∉ Λ := (Finset.mem_sdiff.mp hxB).2
          rw [mem_squareSites] at hyΛ hx_notΛ
          have hx2 : x.2 = -1 := by omega
          refine Finset.mem_image.mpr ⟨x.1.toNat, Finset.mem_range.mpr (by omega), ?_⟩
          ext <;> dsimp only <;> omega
        calc E_Y.card ≤ ((Finset.range n).image (fun i : ℕ => ((i : ℤ), (-1 : ℤ)))).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.range n).card := Finset.card_image_le
          _ = n := Finset.card_range n
      calc |∑ x ∈ E_Y, _|
          ≤ ∑ x ∈ E_Y, |(if (x.1, x.2 + 1) ∈ G_sub.sites then β * M.interaction (ω' x) (ω' (x.1, x.2 + 1)) else 0) -
              (if (x.1, x.2 + 1) ∈ bdyΛ then β * M.interaction (ω x) (ω (x.1, x.2 + 1)) else 0)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x ∈ E_Y, ((M.repDim : ℝ) * β) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hyΛ : (x.1, x.2 + 1) ∈ Λ := (Finset.mem_filter.mp hx).2
            have hy_notB : (x.1, x.2 + 1) ∉ bdyΛ := Finset.disjoint_left.mp hdisj hyΛ
            have hyS : (x.1, x.2 + 1) ∈ G_sub.sites := Finset.mem_union_left bdyΛ hyΛ
            simp only [hyS, hy_notB, ↓reduceIte, sub_zero, abs_mul, abs_of_nonneg hβ]
            have := interaction_abs_le_repDim M (ω' x) (ω' (x.1, x.2 + 1))
            nlinarith
        _ = (E_Y.card : ℝ) * ((M.repDim : ℝ) * β) := by simp
        _ ≤ (n : ℝ) * ((M.repDim : ℝ) * β) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_EY) (by positivity)
        _ = (M.repDim : ℝ) * β * (n : ℝ) := by ring
    linarith [abs_add_le
      (∑ x ∈ bdyΛ,
        ((if (x.1 + 1, x.2) ∈ G_sub.sites then β * M.interaction (ω' x) (ω' (x.1 + 1, x.2)) else 0) -
         (if (x.1 + 1, x.2) ∈ bdyΛ then β * M.interaction (ω x) (ω (x.1 + 1, x.2)) else 0)))
      (∑ x ∈ bdyΛ,
        ((if (x.1, x.2 + 1) ∈ G_sub.sites then β * M.interaction (ω' x) (ω' (x.1, x.2 + 1)) else 0) -
         (if (x.1, x.2 + 1) ∈ bdyΛ then β * M.interaction (ω x) (ω (x.1, x.2 + 1)) else 0)))]
  -- Combine into the final exponential comparison
  have hexp_diff :
      |(∑ x ∈ G_sub.sites, f_dlr x) -
        ((E_bdy + 2 * (n : ℝ) ^ 2 * (M.repDim : ℝ) * β) +
          (-(β / 2) * torusSqChordEnergy M V))| ≤
      6 * (M.repDim : ℝ) * β * (n : ℝ) := by
    have hrearr :
        (∑ x ∈ G_sub.sites, f_dlr x) -
          ((E_bdy + 2 * (n : ℝ) ^ 2 * (M.repDim : ℝ) * β) +
            (-(β / 2) * torusSqChordEnergy M V)) =
        ((∑ x : TorusSite n, f_dlr ((x.1.val : ℤ), (x.2.val : ℤ))) -
          (∑ x : TorusSite n,
            (β * M.interaction (V x) (V (x + stepX n)) +
             β * M.interaction (V x) (V (x + stepY n))))) +
        ((∑ x ∈ bdyΛ, f_dlr x) - E_bdy) := by
      rw [hdlr_split, hΛ_sum, htorus_exp]; ring
    rw [hrearr]
    linarith [abs_add_le
      ((∑ x : TorusSite n, f_dlr ((x.1.val : ℤ), (x.2.val : ℤ))) -
        (∑ x : TorusSite n,
          (β * M.interaction (V x) (V (x + stepX n)) +
           β * M.interaction (V x) (V (x + stepY n)))))
      ((∑ x ∈ bdyΛ, f_dlr x) - E_bdy)]
  have hbounds := abs_le.mp hexp_diff
  dsimp only
  have hdlr_eq : finVolBoltzmann M G_sub η = Real.exp (∑ x ∈ G_sub.sites, f_dlr x) := rfl
  rw [hdlr_eq]
  unfold torusBoltzmannWeight
  rw [← Real.exp_add, ← Real.exp_add]
  constructor
  · apply Real.exp_le_exp.mpr; linarith [hbounds.1]
  · apply Real.exp_le_exp.mpr; linarith [hbounds.2]

/-- DLR boundary oscillation bound: for every infinite-volume DLR Gibbs state `μ` at `β ≥ 0`
and every `n ≥ 1`, the `n × n` square marginal satisfies
`squareMarginal M n μ ≤ exp(12 * repDim * β * n) • torusGibbsMeasure M n β`. -/
public lemma squareMarginal_le_exp_smul_torusGibbs (M : PCMGroupRep)
    {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) [NeZero n]
    (μ : Measure (LatticeConfig M.G)) (hG : IsGibbsState M hβ μ) :
    squareMarginal M n μ ≤
      ENNReal.ofReal (Real.exp (12 * (M.repDim : ℝ) * β * (n : ℝ))) •
        torusGibbsMeasure M n β := by
  have : IsProbabilityMeasure μ := hG.isProb
  have : IsProbabilityMeasure (squareMarginal M n μ) :=
    ⟨by unfold squareMarginal; rw [Measure.map_apply (measurable_restrictToTorus M n) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (torusGibbsMeasure M n β) := torusGibbsMeasure_isProb M n hβ
  rw [Measure.le_iff]
  intro S hS
  rw [Measure.smul_apply, smul_eq_mul]
  set K : ℝ := 6 * (M.repDim : ℝ) * β * (n : ℝ)
  have h2K : 12 * (M.repDim : ℝ) * β * (n : ℝ) = 2 * K := by dsimp only [K]; ring
  rw [h2K]
  -- Reduce ENNReal inequality to toReal inequality (both measures are probability measures)
  suffices hreal :
      (squareMarginal M n μ S).toReal ≤
        Real.exp (2 * K) * (torusGibbsMeasure M n β S).toReal by
    have h1 := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _),
        ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)),
        ENNReal.ofReal_toReal (measure_ne_top _ _)] at h1
    exact h1
  -- Apply DLR specification on squareSites n with F = 1_{restrictToTorus ∈ S}, H = 1
  set Λ := squareSites n
  set F : LocalObs M.G := fun ω => ((S.indicator (fun _ => (1 : ℝ)) (restrictToTorus M n ω) : ℝ) : ℂ)
  set H : LocalObs M.G := fun _ => (1 : ℂ)
  have hF_meas : Measurable F :=
    Complex.continuous_ofReal.measurable.comp
      ((measurable_const.indicator hS).comp (measurable_restrictToTorus M n))
  have hF_bdd : BoundedObs 1 F := fun ω => by
    dsimp only [F]
    rw [Complex.norm_real, Real.norm_eq_abs]
    by_cases h : restrictToTorus M n ω ∈ S
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  have hdlr := hG.dlr_eq Λ F H 1 1 hF_meas measurable_const hF_bdd
    (fun _ => by simp [H]) (fun _ _ _ => rfl)
  -- LHS of hdlr equals Complex.ofReal (squareMarginal M n μ S).toReal
  have hlhs : (∫ ω, F ω * H ω ∂μ).re = (squareMarginal M n μ S).toReal := by
    have hmul : (fun ω => F ω * H ω) = F := by funext ω; simp [H]
    rw [hmul]
    dsimp only [F]
    rw [integral_complex_ofReal, Complex.ofReal_re]
    have hmap : ∫ ω, S.indicator (fun _ => (1 : ℝ)) (restrictToTorus M n ω) ∂μ =
        ∫ V, S.indicator (fun _ => (1 : ℝ)) V ∂(squareMarginal M n μ) :=
      (integral_map (measurable_restrictToTorus M n).aemeasurable
        (measurable_const.indicator hS).aestronglyMeasurable).symm
    rw [hmap, integral_indicator_const _ hS, smul_eq_mul, mul_one, Measure.real]
  rw [← hlhs, hdlr]
  have hmulR : (fun ω => finVolExpect M (dlrSubgraph M hβ Λ ω) F * H ω) =
      fun ω => finVolExpect M (dlrSubgraph M hβ Λ ω) F := by funext ω; simp [H]
  rw [hmulR]
  -- Pointwise bound on (finVolExpect M (dlrSubgraph M hβ Λ ω) F).re
  have hpt_bound : ∀ ω : LatticeConfig M.G,
      (finVolExpect M (dlrSubgraph M hβ Λ ω) F).re ≤
        Real.exp (2 * K) * (torusGibbsMeasure M n β S).toReal := by
    intro ω
    set G_sub := dlrSubgraph M hβ Λ ω
    set e := torusEquivUnpinned M hβ n ω
    set φ := Equiv.piCongrLeft (fun _ => M.G) e
    have hmp : MeasurePreserving φ (M.productHaar (TorusSite n))
        (M.productHaar {x // x ∈ G_sub.unpinned}) :=
      measurePreserving_piCongrLeft (fun _ => M.haarProb) e
    have hZ_torus_pos := torusZ_pos M n hβ
    rcases torus_energy_comparison M hβ n ω with ⟨C_const, hcomp⟩
    -- Express torusGibbsMeasure S as an integral over TorusConfig M n
    have htorus_S : (torusGibbsMeasure M n β S).toReal =
        (torusZ M n β)⁻¹ *
          ∫ V, S.indicator (fun V => torusBoltzmannWeight M n β V) V
            ∂(M.productHaar (TorusSite n)) := by
      unfold torusGibbsMeasure
      rw [withDensity_apply _ hS]
      have hhi : ∀ V : TorusConfig M n, torusBoltzmannWeight M n β V ≤ 1 := fun V => by
        unfold torusBoltzmannWeight; rw [← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        have hb := (torusSqChordEnergy_bounds M n V).1
        nlinarith
      have hint_w : Integrable (fun V => torusBoltzmannWeight M n β V / torusZ M n β)
          (M.productHaar (TorusSite n)) :=
        ((integrable_const 1).mono' (measurable_torusBoltzmannWeight M n β).aestronglyMeasurable
          (Filter.Eventually.of_forall fun V => by
            rw [Real.norm_of_nonneg (by unfold torusBoltzmannWeight; exact le_of_lt (Real.exp_pos _))]
            exact hhi V)).div_const _
      have hint_ind : Integrable (S.indicator (fun V => torusBoltzmannWeight M n β V / torusZ M n β))
          (M.productHaar (TorusSite n)) := hint_w.indicator hS
      rw [← lintegral_indicator hS]
      have hfun_ind : S.indicator (fun V => ENNReal.ofReal (torusBoltzmannWeight M n β V / torusZ M n β)) =
          fun V => ENNReal.ofReal (S.indicator (fun V => torusBoltzmannWeight M n β V / torusZ M n β) V) := by
        funext V; by_cases hV : V ∈ S <;> simp [hV]
      have hnonneg_ind : ∀ V, 0 ≤ S.indicator (fun V => torusBoltzmannWeight M n β V / torusZ M n β) V := by
        intro V
        by_cases hV : V ∈ S
        · rw [Set.indicator_of_mem hV]
          exact div_nonneg (by unfold torusBoltzmannWeight; exact le_of_lt (Real.exp_pos _)) (le_of_lt hZ_torus_pos)
        · simp [Set.indicator_of_notMem hV]
      rw [hfun_ind, ← ofReal_integral_eq_lintegral_ofReal hint_ind
        (Filter.Eventually.of_forall hnonneg_ind)]
      rw [ENNReal.toReal_ofReal (integral_nonneg hnonneg_ind)]
      have hdiv_ind : S.indicator (fun V => torusBoltzmannWeight M n β V / torusZ M n β) =
          fun V => (torusZ M n β)⁻¹ * S.indicator (fun V => torusBoltzmannWeight M n β V) V := by
        funext V; by_cases hV : V ∈ S <;> simp [hV, div_eq_inv_mul]
      rw [hdiv_ind, integral_const_mul]
    -- Change variables in finVolZ and finVolExpect via hmp.map_eq + integral_map
    have hφ_meas : Measurable φ :=
      measurable_pi_iff.mpr fun y => by
        have hfun : (fun V : TorusConfig M n => φ V y) = fun V => V (e.symm y) := by
          funext V
          have h := Equiv.piCongrLeft_apply_apply (fun _ => M.G) e V (e.symm y)
          rwa [e.apply_symm_apply] at h
        rw [hfun]
        exact measurable_eval_torus M n (e.symm y)
    have hboltz_η_meas : Measurable (fun η : {x // x ∈ G_sub.unpinned} → M.G => finVolBoltzmann M G_sub η) := by
      unfold finVolBoltzmann
      have hext_meas : ∀ z : LatticeSite,
          Measurable (fun η : {x // x ∈ G_sub.unpinned} → M.G => G_sub.extendConfig η z) := by
        intro z
        unfold FiniteSubgraphData.extendConfig
        by_cases hzu : z ∈ G_sub.unpinned
        · have hfun : (fun η : {x // x ∈ G_sub.unpinned} → M.G =>
              if hx : z ∈ G_sub.unpinned then η ⟨z, hx⟩ else G_sub.pinValues z) =
              fun η => η ⟨z, hzu⟩ := by funext η; simp [hzu]
          rw [hfun]; exact measurable_pi_apply (⟨z, hzu⟩ : {x // x ∈ G_sub.unpinned})
        · have hfun : (fun η : {x // x ∈ G_sub.unpinned} → M.G =>
              if hx : z ∈ G_sub.unpinned then η ⟨z, hx⟩ else G_sub.pinValues z) =
              fun _ => G_sub.pinValues z := by funext η; simp [hzu]
          rw [hfun]; exact measurable_const
      refine Real.continuous_exp.measurable.comp (Finset.measurable_sum _ fun x _ => Measurable.add ?_ ?_)
      · by_cases hx : (x.1 + 1, x.2) ∈ G_sub.sites
        · have hfun : (fun η : {x // x ∈ G_sub.unpinned} → M.G =>
              if (x.1 + 1, x.2) ∈ G_sub.sites then
                G_sub.edgeCoupling x (x.1 + 1, x.2) *
                  M.interaction (G_sub.extendConfig η x) (G_sub.extendConfig η (x.1 + 1, x.2))
              else 0) = fun η =>
                G_sub.edgeCoupling x (x.1 + 1, x.2) *
                  M.interaction (G_sub.extendConfig η x) (G_sub.extendConfig η (x.1 + 1, x.2)) := by
            funext η; simp [hx]
          rw [hfun]
          exact measurable_const.mul (measurable_interaction_of M (hext_meas x) (hext_meas (x.1 + 1, x.2)))
        · have hfun : (fun η : {x // x ∈ G_sub.unpinned} → M.G =>
              if (x.1 + 1, x.2) ∈ G_sub.sites then
                G_sub.edgeCoupling x (x.1 + 1, x.2) *
                  M.interaction (G_sub.extendConfig η x) (G_sub.extendConfig η (x.1 + 1, x.2))
              else 0) = fun _ => 0 := by funext η; simp [hx]
          rw [hfun]; exact measurable_const
      · by_cases hx : (x.1, x.2 + 1) ∈ G_sub.sites
        · have hfun : (fun η : {x // x ∈ G_sub.unpinned} → M.G =>
              if (x.1, x.2 + 1) ∈ G_sub.sites then
                G_sub.edgeCoupling x (x.1, x.2 + 1) *
                  M.interaction (G_sub.extendConfig η x) (G_sub.extendConfig η (x.1, x.2 + 1))
              else 0) = fun η =>
                G_sub.edgeCoupling x (x.1, x.2 + 1) *
                  M.interaction (G_sub.extendConfig η x) (G_sub.extendConfig η (x.1, x.2 + 1)) := by
            funext η; simp [hx]
          rw [hfun]
          exact measurable_const.mul (measurable_interaction_of M (hext_meas x) (hext_meas (x.1, x.2 + 1)))
        · have hfun : (fun η : {x // x ∈ G_sub.unpinned} → M.G =>
              if (x.1, x.2 + 1) ∈ G_sub.sites then
                G_sub.edgeCoupling x (x.1, x.2 + 1) *
                  M.interaction (G_sub.extendConfig η x) (G_sub.extendConfig η (x.1, x.2 + 1))
              else 0) = fun _ => 0 := by funext η; simp [hx]
          rw [hfun]; exact measurable_const
    have hZ_eq : finVolZ M G_sub =
        ∫ V, finVolBoltzmann M G_sub (φ V) ∂(M.productHaar (TorusSite n)) := by
      unfold finVolZ
      rw [← hmp.map_eq, integral_map hφ_meas.aemeasurable hboltz_η_meas.aestronglyMeasurable]
    have hrestr : ∀ V : TorusConfig M n, restrictToTorus M n (G_sub.extendConfig (φ V)) = V := by
      intro V; funext x
      dsimp only [restrictToTorus, FiniteSubgraphData.extendConfig]
      have hx : ((x.1.val : ℤ), (x.2.val : ℤ)) ∈ G_sub.unpinned := (e x).2
      simp only [hx, ↓reduceDIte]
      exact Equiv.piCongrLeft_apply_apply (fun _ => M.G) e V x
    have hF_ext_meas : Measurable (fun η : {x // x ∈ G_sub.unpinned} → M.G => F (G_sub.extendConfig η)) := by
      refine hF_meas.comp (measurable_pi_iff.mpr fun x => ?_)
      dsimp only [FiniteSubgraphData.extendConfig]
      by_cases hxu : x ∈ G_sub.unpinned
      · have hfun : (fun η : {x // x ∈ G_sub.unpinned} → M.G =>
            if hx : x ∈ G_sub.unpinned then η ⟨x, hx⟩ else G_sub.pinValues x) =
            fun η => η ⟨x, hxu⟩ := by funext η; simp [hxu]
        rw [hfun]; exact measurable_pi_apply (⟨x, hxu⟩ : {y // y ∈ G_sub.unpinned})
      · have hfun : (fun η : {x // x ∈ G_sub.unpinned} → M.G =>
            if hx : x ∈ G_sub.unpinned then η ⟨x, hx⟩ else G_sub.pinValues x) =
            fun _ => G_sub.pinValues x := by funext η; simp [hxu]
        rw [hfun]; exact measurable_const
    have hnum_eq :
        ∫ η, ((finVolBoltzmann M G_sub η : ℝ) : ℂ) * F (G_sub.extendConfig η)
            ∂(M.productHaar {x // x ∈ G_sub.unpinned}) =
        Complex.ofReal (∫ V, S.indicator (fun V => finVolBoltzmann M G_sub (φ V)) V
            ∂(M.productHaar (TorusSite n))) := by
      set g_η : ({x // x ∈ G_sub.unpinned} → M.G) → ℂ :=
        fun η => ((finVolBoltzmann M G_sub η : ℝ) : ℂ) * F (G_sub.extendConfig η)
      have hg_η_meas : Measurable g_η :=
        (Complex.continuous_ofReal.measurable.comp hboltz_η_meas).mul hF_ext_meas
      change ∫ η, g_η η ∂(M.productHaar {x // x ∈ G_sub.unpinned}) = _
      rw [← hmp.map_eq, integral_map hφ_meas.aemeasurable hg_η_meas.aestronglyMeasurable]
      have hfun : (fun V : TorusConfig M n => g_η (φ V)) =
          fun V => Complex.ofReal (S.indicator (fun V => finVolBoltzmann M G_sub (φ V)) V) := by
        funext V
        dsimp only [g_η, F]
        rw [hrestr V, ← Complex.ofReal_mul]
        congr 1
        by_cases hV : V ∈ S <;> simp [hV]
      rw [hfun, integral_complex_ofReal]
    have hboltz_meas : Measurable (fun V : TorusConfig M n => finVolBoltzmann M G_sub (φ V)) :=
      hboltz_η_meas.comp hφ_meas
    have hhi_torus : ∀ V : TorusConfig M n, torusBoltzmannWeight M n β V ≤ 1 := fun V => by
      unfold torusBoltzmannWeight; rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have hb := (torusSqChordEnergy_bounds M n V).1
      nlinarith
    have hint_torus : Integrable (torusBoltzmannWeight M n β) (M.productHaar (TorusSite n)) :=
      (integrable_const 1).mono' (measurable_torusBoltzmannWeight M n β).aestronglyMeasurable
        (Filter.Eventually.of_forall fun V => by
          rw [Real.norm_of_nonneg (by unfold torusBoltzmannWeight; exact le_of_lt (Real.exp_pos _))]
          exact hhi_torus V)
    have hint_boltz : Integrable (fun V => finVolBoltzmann M G_sub (φ V))
        (M.productHaar (TorusSite n)) :=
      (integrable_const (Real.exp (C_const + K))).mono' hboltz_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun V => by
          rw [Real.norm_of_nonneg (by unfold finVolBoltzmann; exact le_of_lt (Real.exp_pos _))]
          calc finVolBoltzmann M G_sub (φ V)
              ≤ Real.exp (C_const + K) * torusBoltzmannWeight M n β V := (hcomp V).2
            _ ≤ Real.exp (C_const + K) * 1 :=
                mul_le_mul_of_nonneg_left (hhi_torus V) (le_of_lt (Real.exp_pos _))
            _ = Real.exp (C_const + K) := mul_one _)
    -- Lower bound finVolZ and upper bound numerator
    have hZ_lower : Real.exp (C_const - K) * torusZ M n β ≤ finVolZ M G_sub := by
      rw [hZ_eq]
      unfold torusZ
      rw [← integral_const_mul]
      exact integral_mono (hint_torus.const_mul _) hint_boltz (fun V => (hcomp V).1)
    have hZ_pos : 0 < finVolZ M G_sub :=
      lt_of_lt_of_le (mul_pos (Real.exp_pos _) hZ_torus_pos) hZ_lower
    have hnum_upper :
        ∫ V, S.indicator (fun V => finVolBoltzmann M G_sub (φ V)) V
            ∂(M.productHaar (TorusSite n)) ≤
        Real.exp (C_const + K) *
          ∫ V, S.indicator (fun V => torusBoltzmannWeight M n β V) V
            ∂(M.productHaar (TorusSite n)) := by
      rw [← integral_const_mul]
      refine integral_mono (hint_boltz.indicator hS) ((hint_torus.indicator hS).const_mul _) fun V => ?_
      by_cases hV : V ∈ S
      · simp only [Set.indicator_of_mem hV]; exact (hcomp V).2
      · simp [Set.indicator_of_notMem hV]
    have hre_eq : (finVolExpect M G_sub F).re =
        (finVolZ M G_sub)⁻¹ *
          ∫ V, S.indicator (fun V => finVolBoltzmann M G_sub (φ V)) V
            ∂(M.productHaar (TorusSite n)) := by
      unfold finVolExpect
      rw [hnum_eq, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre_eq, htorus_S]
    have hnum_nn : 0 ≤ ∫ V, S.indicator (fun V => torusBoltzmannWeight M n β V) V
        ∂(M.productHaar (TorusSite n)) :=
      integral_nonneg fun V => by
        by_cases hV : V ∈ S
        · rw [Set.indicator_of_mem hV]; exact by unfold torusBoltzmannWeight; exact le_of_lt (Real.exp_pos _)
        · simp [Set.indicator_of_notMem hV]
    have hinv_le : (finVolZ M G_sub)⁻¹ ≤ (Real.exp (C_const - K) * torusZ M n β)⁻¹ :=
      inv_anti₀ (mul_pos (Real.exp_pos _) hZ_torus_pos) hZ_lower
    have hratio : Real.exp (C_const + K) * (Real.exp (C_const - K))⁻¹ = Real.exp (2 * K) := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    calc (finVolZ M G_sub)⁻¹ *
          ∫ V, S.indicator (fun V => finVolBoltzmann M G_sub (φ V)) V
            ∂(M.productHaar (TorusSite n))
        ≤ (Real.exp (C_const - K) * torusZ M n β)⁻¹ *
          (Real.exp (C_const + K) *
            ∫ V, S.indicator (fun V => torusBoltzmannWeight M n β V) V
              ∂(M.productHaar (TorusSite n))) := by
          refine mul_le_mul hinv_le hnum_upper ?_ (inv_nonneg.mpr (le_of_lt (mul_pos (Real.exp_pos _) hZ_torus_pos)))
          exact integral_nonneg fun V => by
            by_cases hV : V ∈ S
            · rw [Set.indicator_of_mem hV]; exact by unfold finVolBoltzmann; exact le_of_lt (Real.exp_pos _)
            · simp [Set.indicator_of_notMem hV]
      _ = (Real.exp (C_const + K) * (Real.exp (C_const - K))⁻¹) *
            ((torusZ M n β)⁻¹ *
              ∫ V, S.indicator (fun V => torusBoltzmannWeight M n β V) V
                ∂(M.productHaar (TorusSite n))) := by
          rw [mul_inv]; ring
      _ = Real.exp (2 * K) *
            ((torusZ M n β)⁻¹ *
              ∫ V, S.indicator (fun V => torusBoltzmannWeight M n β V) V
                ∂(M.productHaar (TorusSite n))) := by rw [hratio]
  -- Integrate hpt_bound over μ (handling non-integrability trivially via integral_undef)
  by_cases hInt : Integrable (fun ω => finVolExpect M (dlrSubgraph M hβ Λ ω) F) μ
  · have hre_int : (∫ ω, finVolExpect M (dlrSubgraph M hβ Λ ω) F ∂μ).re =
        ∫ ω, (finVolExpect M (dlrSubgraph M hβ Λ ω) F).re ∂μ :=
      (Complex.reCLM.integral_comp_comm hInt).symm
    rw [hre_int]
    have hmono := integral_mono (Complex.reCLM.integrable_comp hInt)
      (integrable_const (Real.exp (2 * K) * (torusGibbsMeasure M n β S).toReal)) hpt_bound
    have hconst_int : ∫ _ω, Real.exp (2 * K) * (torusGibbsMeasure M n β S).toReal ∂μ =
        Real.exp (2 * K) * (torusGibbsMeasure M n β S).toReal := by simp
    change (∫ ω, Complex.reCLM (finVolExpect M (dlrSubgraph M hβ Λ ω) F) ∂μ) ≤ _
    exact le_trans hmono (le_of_eq hconst_int)
  · rw [integral_undef hInt, Complex.zero_re]
    exact mul_nonneg (le_of_lt (Real.exp_pos _)) ENNReal.toReal_nonneg

/-! ### Complete proof of Lemma 5.1 (`lemma_5_1_terminal_entropy_proof`) -/

private lemma torusDim_eq_mul_pow (m L N : ℕ) : torusDim m L N = m * L ^ N := by
  induction N with
  | zero => simp [torusDim]
  | succ k ih =>
    dsimp only [torusDim]
    rw [ih, pow_succ, mul_assoc]

private lemma blockCouplingSeq_eq_rec (M : PCMGroupRep)
    (B : BlockClosureExternalInputs M) (β H : ℝ) (N : ℕ) :
    (Nat.rec β (fun k bk =>
      let Hj := blockHj M B.L H (N - k)
      bk + B.alpha k + B.kappa_seq k / bk + B.delta_rem k Hj bk) : ℕ → ℝ) =
    blockCouplingSeq M B β H N := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    change (let bk := Nat.rec β (fun k bk =>
        let Hj := blockHj M B.L H (N - k)
        bk + B.alpha k + B.kappa_seq k / bk + B.delta_rem k Hj bk) k;
      let Hj := blockHj M B.L H (N - k);
      bk + B.alpha k + B.kappa_seq k / bk + B.delta_rem k Hj bk) = _
    dsimp only [blockCouplingSeq]
    rw [ih]

private lemma measurable_torusCappedChordSum (M : PCMGroupRep) (m : ℕ) [NeZero m] (t : ℝ) :
    Measurable (torusCappedChordSum M (m := m) t) := by
  unfold torusCappedChordSum
  refine Finset.measurable_sum _ fun x _ => Measurable.add ?_ ?_
  · have hm := measurable_torusEdgeChord M m x (stepX m)
    exact (hm.pow_const 2).min (measurable_const.mul hm)
  · have hm := measurable_torusEdgeChord M m x (stepY m)
    exact (hm.pow_const 2).min (measurable_const.mul hm)

/-- Complete proof of Lemma 5.1 (`lem:terminal-entropy`). -/
public theorem lemma_5_1_terminal_entropy_proof (M : PCMGroupRep)
    (B : BlockClosureExternalInputs M) :
    ∃ Cent > 0,
      (∀ (β : ℝ) (hβ : 0 < β) (H : ℝ) (N : ℕ) (dir : CoordDir),
        AdmittedTerminalDepth M B β H N →
        0 < terminalCutoff B.P H → terminalCutoff B.P H ≤ 1 →
        (∀ (m : ℕ) [NeZero m], IsAdmittedPeriodAt B.C_adm β m →
          let W_m := B.terminalWeight m N H (blockCouplingSeq M B β H N N)
          let Z_m := ∫ V, W_m V ∂(M.productHaar (TorusSite m))
          0 < Z_m ∧
          (torusGibbsMeasure M (torusDim m B.L N) β).bind (B.iteratedBlockKernel m β H N) =
            (M.productHaar (TorusSite m)).withDensity
              (fun V => ENNReal.ofReal (W_m V / Z_m))) →
        ∀ (μ : Measure (LatticeConfig M.G)),
          IsGibbsState M (le_of_lt hβ) μ →
          IsTranslationInvariant M μ →
          terminalSqEdgeExpect M B μ β H N dir ≤ Cent * Real.log H / (H * terminalCutoff B.P H)) ∧
      (∀ η > 0, ∃ H₁ ≥ B.H0, ∀ H ≥ H₁,
        0 < terminalCutoff B.P H ∧ terminalCutoff B.P H ≤ 1 ∧
        Cent * Real.log H / (H * terminalCutoff B.P H) ≤ η) := by
  set CZ : ℝ := (M.dim : ℝ) / 2 + |Real.log B.c_haar|
  set D : ℝ := 2 * Real.sqrt (M.repDim : ℝ) + 1
  set Cent : ℝ := D * (CZ + 2 * B.CW) / B.cW + 1
  have hcW_pos : 0 < B.cW := by unfold BlockClosureExternalInputs.cW; linarith [B.hd0]
  have hCW_pos : 0 < B.CW := by
    unfold BlockClosureExternalInputs.CW
    linarith [B.hCR, B.hCXi, B.hCE]
  have hCZ_nn : 0 ≤ CZ := add_nonneg (by positivity) (abs_nonneg _)
  have hD_pos : 0 < D := by dsimp only [D]; linarith [Real.sqrt_nonneg (M.repDim : ℝ)]
  have hCent_pos : 0 < Cent := by dsimp only [Cent]; positivity
  refine ⟨Cent, hCent_pos, ?_, ?_⟩
  · -- Part 1: Uniform terminal squared-edge expectation bound
    intro β hβ H N dir hAdm ht_pos ht_le1 hPush μ hGibbs hTrans
    have : IsProbabilityMeasure μ := hGibbs.isProb
    rcases hAdm with ⟨hH_ge, _hH_eq, _hHj_le, hband⟩
    have hH8 : 8 ≤ H := le_trans B.hH0 hH_ge
    have hH_pos : 0 < H := by linarith
    have hlogH_ge1 : 1 ≤ Real.log H := by
      have hexp1 : Real.exp 1 ≤ 8 := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log H := Real.log_le_log (Real.exp_pos 1) (by linarith)
    set t : ℝ := terminalCutoff B.P H
    set b_term : ℝ := blockCouplingSeq M B β H N N
    have hb_band := hband N (le_refl N)
    rw [Nat.sub_self] at hb_band
    have hH0_eq : blockHj M B.L H 0 = H := by simp [blockHj]
    rw [hH0_eq] at hb_band
    -- Define the capped-chord integrand φ(u, v) and its ancestral expectation I_cap
    set φ : M.G → M.G → ℝ := fun u v => min (M.chordDist u v ^ 2) (t * M.chordDist u v)
    have hφ_meas : Measurable (Function.uncurry φ) := by
      dsimp only [φ, Function.uncurry]
      exact ((measurable_chordDist_pair M).pow_const 2).min
        (measurable_const.mul (measurable_chordDist_pair M))
    have hφ_nn : ∀ u v, 0 ≤ φ u v := fun u v =>
      le_min (sq_nonneg _) (mul_nonneg (le_of_lt ht_pos) (Real.sqrt_nonneg _))
    have hφ_bdd : ∃ C, ∀ u v, |φ u v| ≤ C := by
      refine ⟨4 * (M.repDim : ℝ), fun u v => ?_⟩
      rw [abs_of_nonneg (hφ_nn u v)]
      have h1 := chordDist_sq_eq_interaction M u v
      have h2 := neg_le_of_abs_le (interaction_abs_le_repDim M u v)
      exact le_trans (min_le_left _ _) (by linarith)
    set ox : ℤ := match dir with | .time => (B.L ^ N : ℤ) | .space => 0
    set oy : ℤ := match dir with | .time => 0 | .space => (B.L ^ N : ℤ)
    set I_cap : ℝ := ∫ ω, (∫ u, ∫ v, φ u v
      ∂(B.ancestralKernel β H N (readAncestralBlock B.L N ox oy ω))
      ∂(B.ancestralKernel β H N (readAncestralBlock B.L N 0 0 ω))) ∂μ
    -- Step 1: Bound terminalSqEdgeExpect by D * t⁻¹ * I_cap via chordDist_sq_le_capped
    have hsq_le_cap : terminalSqEdgeExpect M B μ β H N dir ≤ D * t⁻¹ * I_cap := by
      unfold terminalSqEdgeExpect
      dsimp only [I_cap]
      rw [← integral_const_mul]
      have hconst_nn : 0 ≤ D * t⁻¹ := by positivity
      have hmeas_inner : ∀ (f : M.G → M.G → ℝ), Measurable (Function.uncurry f) →
          (∃ C, ∀ u v, |f u v| ≤ C) →
          ∀ ω, Integrable (fun u => ∫ v, f u v
            ∂(B.ancestralKernel β H N (readAncestralBlock B.L N ox oy ω)))
            (B.ancestralKernel β H N (readAncestralBlock B.L N 0 0 ω)) := by
        intro f hf ⟨Cf, hCf⟩ ω
        have hm1 : Measurable (fun u => ∫ v, f u v
            ∂(B.ancestralKernel β H N (readAncestralBlock B.L N ox oy ω))) :=
          hf.stronglyMeasurable.integral_prod_right'.measurable
        refine (integrable_const (max 0 Cf)).mono' hm1.aestronglyMeasurable
          (Filter.Eventually.of_forall fun u => ?_)
        calc ‖∫ v, f u v ∂(B.ancestralKernel β H N (readAncestralBlock B.L N ox oy ω))‖
            ≤ ∫ v, ‖f u v‖ ∂(B.ancestralKernel β H N (readAncestralBlock B.L N ox oy ω)) :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _v, max 0 Cf ∂(B.ancestralKernel β H N (readAncestralBlock B.L N ox oy ω)) :=
              integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
                (integrable_const _) (Filter.Eventually.of_forall fun v => by
                  dsimp only; rw [Real.norm_eq_abs]; exact le_trans (hCf u v) (le_max_right _ _))
          _ = max 0 Cf := by simp
      have hmeas_read : ∀ a b : ℤ,
          Measurable (fun ω : LatticeConfig M.G => readAncestralBlock B.L N a b ω) := fun a b =>
        measurable_pi_iff.mpr fun p => measurable_pi_apply (a + (p.1.val : ℤ), b + (p.2.val : ℤ))
      have hmeas_outer : ∀ (f : M.G → M.G → ℝ), Measurable (Function.uncurry f) →
          (∃ C, ∀ u v, |f u v| ≤ C) →
          Integrable (fun ω => ∫ u, ∫ v, f u v
            ∂(B.ancestralKernel β H N (readAncestralBlock B.L N ox oy ω))
            ∂(B.ancestralKernel β H N (readAncestralBlock B.L N 0 0 ω))) μ := by
        intro f hf ⟨Cf, hCf⟩
        have hstep1 : Measurable (fun p : M.G × (AncestralSite B.L N → M.G) =>
            ∫ v, f p.1 v ∂(B.ancestralKernel β H N p.2)) := by
          have hm : Measurable (fun q : (M.G × (AncestralSite B.L N → M.G)) × M.G => f q.1.1 q.2) :=
            hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
          set κ₁ : Kernel (M.G × (AncestralSite B.L N → M.G)) M.G :=
            (B.ancestralKernel β H N).comap (Prod.snd : M.G × (AncestralSite B.L N → M.G) → _) measurable_snd
          have : IsMarkovKernel κ₁ := inferInstance
          exact (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ₁)).measurable
        have hstep2 : Measurable (fun p : (AncestralSite B.L N → M.G) × (AncestralSite B.L N → M.G) =>
            ∫ u, (∫ v, f u v ∂(B.ancestralKernel β H N p.2)) ∂(B.ancestralKernel β H N p.1)) := by
          have hm : Measurable (fun q : ((AncestralSite B.L N → M.G) × (AncestralSite B.L N → M.G)) × M.G =>
              ∫ v, f q.2 v ∂(B.ancestralKernel β H N q.1.2)) :=
            hstep1.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
          set κ₂ : Kernel ((AncestralSite B.L N → M.G) × (AncestralSite B.L N → M.G)) M.G :=
            (B.ancestralKernel β H N).comap (Prod.fst : (AncestralSite B.L N → M.G) × (AncestralSite B.L N → M.G) → _) measurable_fst
          have : IsMarkovKernel κ₂ := inferInstance
          exact (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ₂)).measurable
        have hmeas_ω : Measurable (fun ω => ∫ u, ∫ v, f u v
            ∂(B.ancestralKernel β H N (readAncestralBlock B.L N ox oy ω))
            ∂(B.ancestralKernel β H N (readAncestralBlock B.L N 0 0 ω))) :=
          hstep2.comp ((hmeas_read 0 0).prodMk (hmeas_read ox oy))
        refine (integrable_const (max 0 Cf)).mono' hmeas_ω.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => ?_)
        calc ‖∫ u, ∫ v, f u v ∂(B.ancestralKernel β H N (readAncestralBlock B.L N ox oy ω))
              ∂(B.ancestralKernel β H N (readAncestralBlock B.L N 0 0 ω))‖
            ≤ ∫ u, ‖∫ v, f u v ∂(B.ancestralKernel β H N (readAncestralBlock B.L N ox oy ω))‖
              ∂(B.ancestralKernel β H N (readAncestralBlock B.L N 0 0 ω)) :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _u, max 0 Cf ∂(B.ancestralKernel β H N (readAncestralBlock B.L N 0 0 ω)) := by
              refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
                (integrable_const _) (Filter.Eventually.of_forall fun u => ?_)
              calc ‖∫ v, f u v ∂(B.ancestralKernel β H N (readAncestralBlock B.L N ox oy ω))‖
                  ≤ ∫ v, ‖f u v‖ ∂(B.ancestralKernel β H N (readAncestralBlock B.L N ox oy ω)) :=
                    norm_integral_le_integral_norm _
                _ ≤ ∫ _v, max 0 Cf ∂(B.ancestralKernel β H N (readAncestralBlock B.L N ox oy ω)) :=
                    integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
                      (integrable_const _) (Filter.Eventually.of_forall fun v => by
                        dsimp only; rw [Real.norm_eq_abs]; exact le_trans (hCf u v) (le_max_right _ _))
                _ = max 0 Cf := by simp
          _ = max 0 Cf := by simp
      have hsq_meas : Measurable (Function.uncurry (fun u v : M.G => M.chordDist u v ^ 2)) :=
        (measurable_chordDist_pair M).pow_const 2
      have hsq_bdd : ∃ C, ∀ u v : M.G, |M.chordDist u v ^ 2| ≤ C := by
        refine ⟨4 * (M.repDim : ℝ), fun u v => ?_⟩
        rw [abs_of_nonneg (sq_nonneg _), chordDist_sq_eq_interaction]
        have := neg_le_of_abs_le (interaction_abs_le_repDim M u v)
        linarith
      refine integral_mono (hmeas_outer _ hsq_meas hsq_bdd)
        ((hmeas_outer φ hφ_meas hφ_bdd).const_mul _) fun ω => ?_
      dsimp only
      rw [← integral_const_mul]
      refine integral_mono (hmeas_inner _ hsq_meas hsq_bdd ω)
        ((hmeas_inner φ hφ_meas hφ_bdd ω).const_mul _) fun u => ?_
      dsimp only
      rw [← integral_const_mul]
      have hint_v1 : Integrable (fun v => M.chordDist u v ^ 2)
          (B.ancestralKernel β H N (readAncestralBlock B.L N ox oy ω)) :=
        (integrable_const (4 * (M.repDim : ℝ))).mono'
          ((hsq_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun v => by
            rw [Real.norm_of_nonneg (sq_nonneg _), chordDist_sq_eq_interaction]
            linarith [neg_le_of_abs_le (interaction_abs_le_repDim M u v)])
      have hint_v2 : Integrable (fun v => φ u v)
          (B.ancestralKernel β H N (readAncestralBlock B.L N ox oy ω)) :=
        (integrable_const (4 * (M.repDim : ℝ))).mono'
          ((hφ_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun v => by
            rw [Real.norm_of_nonneg (hφ_nn u v)]
            have h1 := chordDist_sq_eq_interaction M u v
            have h2 := neg_le_of_abs_le (interaction_abs_le_repDim M u v)
            exact le_trans (min_le_left _ _) (by linarith))
      exact integral_mono hint_v1 (hint_v2.const_mul _) fun v =>
        chordDist_sq_le_capped M u v ht_pos ht_le1
    -- Step 2: For every scale-admitted dyadic period m = 2^p, derive the KL bound on I_cap
    have hKL_m : ∀ p : ℕ, 2 ≤ p →
        B.C_adm * (Nat.ceil ((Real.log β) ^ 2) : ℝ) ≤ ((2 ^ p : ℕ) : ℝ) →
        let m : ℕ := 2 ^ p
        B.cW * H * ((m : ℝ) * ((m : ℝ) - 1)) * I_cap ≤
          (CZ + 2 * B.CW) * Real.log H * (m : ℝ) ^ 2 +
            12 * (M.repDim : ℝ) * β * ((B.L ^ N : ℕ) : ℝ) * (m : ℝ) := by
      intro p hp hm_size m
      have hm_pos : 0 < m := by positivity
      have : NeZero m := ⟨ne_of_gt hm_pos⟩
      have hm_adm : IsAdmittedPeriodAt B.C_adm β m := ⟨⟨p, hp, rfl⟩, hm_size⟩
      set n := torusDim m B.L N
      have : NeZero n := inferInstance
      set μ_n := squareMarginal M n μ
      set τ_n := torusGibbsMeasure M n β
      have : IsProbabilityMeasure μ_n :=
        ⟨by unfold μ_n squareMarginal; rw [Measure.map_apply (measurable_restrictToTorus M n) MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
      have : IsProbabilityMeasure τ_n := torusGibbsMeasure_isProb M n (le_of_lt hβ)
      set K_m := B.iteratedBlockKernel m β H N
      set ν_m := μ_n.bind K_m
      set P_m := τ_n.bind K_m
      have : IsProbabilityMeasure ν_m := by
        change IsProbabilityMeasure (K_m ∘ₘ μ_n); infer_instance
      have : IsProbabilityMeasure P_m := by
        change IsProbabilityMeasure (K_m ∘ₘ τ_n); infer_instance
      -- KL bound on square marginal by the DLR comparison and the bound from uniform domination, pushed forward via Data Processing
      have hdom := squareMarginal_le_exp_smul_torusGibbs M (le_of_lt hβ) n μ hGibbs
      have hK_nn : 0 ≤ 12 * (M.repDim : ℝ) * β * (n : ℝ) := by positivity
      have hkl_n : klDiv μ_n τ_n ≤ ENNReal.ofReal (12 * (M.repDim : ℝ) * β * (n : ℝ)) :=
        klDiv_le_of_le_exp_smul μ_n τ_n hK_nn hdom
      have hkl_m : klDiv ν_m P_m ≤ ENNReal.ofReal (12 * (M.repDim : ℝ) * β * (n : ℝ)) :=
        le_trans (klDiv_comp_right_le μ_n τ_n K_m) hkl_n
      -- Apply the KL lower bound using hPush and terminal weight upper bound
      rcases hPush m hm_adm with ⟨hZ_pos, hP_eq⟩
      set W_m := B.terminalWeight m N H b_term
      set Z_m := ∫ V, W_m V ∂(M.productHaar (TorusSite m))
      set B_fun : TorusConfig M m → ℝ := fun V => B.cW * H * torusCappedChordSum M t V
      have hB_meas : Measurable B_fun :=
        measurable_const.mul (measurable_torusCappedChordSum M m t)
      have hB_bdd : ∃ MB : ℝ, ∀ V, |B_fun V| ≤ MB := by
        refine ⟨B.cW * H * (8 * (m : ℝ) ^ 2 * (M.repDim : ℝ)), fun V => ?_⟩
        have hsum_nn : 0 ≤ torusCappedChordSum M t V := by
          unfold torusCappedChordSum
          exact Finset.sum_nonneg fun x _ => add_nonneg (hφ_nn _ _) (hφ_nn _ _)
        rw [abs_of_nonneg (by positivity)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hle_sq : torusCappedChordSum M t V ≤ torusSqChordEnergy M V := by
          unfold torusCappedChordSum torusSqChordEnergy
          exact Finset.sum_le_sum fun x _ => add_le_add (min_le_left _ _) (min_le_left _ _)
        exact le_trans hle_sq (torusSqChordEnergy_bounds M m V).2
      have hW_le : ∀ V, W_m V ≤ Real.exp (B.CW * (m : ℝ) ^ 2 - B_fun V) := by
        intro V
        dsimp only [W_m, BlockClosureExternalInputs.terminalWeight,
          BlockClosureExternalInputs.layerWeight, retainedDensityWeight, B_fun]
        have hE_lo := B.energy_lower m N t V ht_pos
        have herr := neg_le_of_abs_le (B.error_bound m N H b_term V hH_ge hb_band.1 hb_band.2)
        have hcov := B.cover_upper m N H b_term V hH_ge hb_band.1 hb_band.2
        have hsum_nn : 0 ≤ torusCappedChordSum M t V := by
          unfold torusCappedChordSum
          exact Finset.sum_nonneg fun x _ => add_nonneg (hφ_nn _ _) (hφ_nn _ _)
        have hbE : B.cW * H * torusCappedChordSum M t V ≤
            b_term * B.retainedEnergy m N t V := by
          unfold BlockClosureExternalInputs.cW
          have h1 : B.d0 * torusCappedChordSum M t V ≤ B.retainedEnergy m N t V := hE_lo
          have h2 : (H / 2) * (B.d0 * torusCappedChordSum M t V) ≤
              b_term * B.retainedEnergy m N t V :=
            mul_le_mul hb_band.1 h1 (mul_nonneg (le_of_lt B.hd0) hsum_nn) (by linarith)
          linarith
        have hCW_ge : B.CR + B.CXi ≤ B.CW := by
          unfold BlockClosureExternalInputs.CW; linarith [B.hCE]
        calc Real.exp (-b_term * B.retainedEnergy m N t V - B.retainedError m N t b_term V) *
              B.retainedCover m N t b_term V
            ≤ Real.exp (-b_term * B.retainedEnergy m N t V - B.retainedError m N t b_term V) *
              Real.exp (B.CXi * (m : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hcov (le_of_lt (Real.exp_pos _))
          _ = Real.exp (-b_term * B.retainedEnergy m N t V - B.retainedError m N t b_term V +
                B.CXi * (m : ℝ) ^ 2) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (B.CW * (m : ℝ) ^ 2 - B.cW * H * torusCappedChordSum M t V) := by
              apply Real.exp_le_exp.mpr
              nlinarith [sq_nonneg (m : ℝ)]
      have hlb := klDiv_density_lower_bound ν_m P_m (M.productHaar (TorusSite m))
        W_m B_fun Z_m (B.CW * (m : ℝ) ^ 2) (12 * (M.repDim : ℝ) * β * (n : ℝ))
        hZ_pos hK_nn hB_meas hB_bdd hP_eq hW_le hkl_m
      -- Apply Auxiliary fact 4 (small-ball log Z lower bound)
      have hlogZ := (small_ball_logZ_lower M B m N H b_term hH_ge hb_band.1 hb_band.2).2
      -- Relate ∫ B_fun ∂ν_m to I_cap via B.iterated_block_edge_marginal on the m(m - 1) non-wrapping edges
      classical
      set S_1d : Finset (ZMod m) := (Finset.univ : Finset (ZMod m)).erase ((m - 1 : ℕ) : ZMod m)
      have hS_1d_card : S_1d.card = m - 1 := by
        dsimp only [S_1d]
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      have hS_1d_mem : ∀ a : ZMod m, a ∈ S_1d → a.val + 1 < m := by
        intro a ha
        have hne : a ≠ ((m - 1 : ℕ) : ZMod m) := (Finset.mem_erase.mp ha).1
        have hlt := ZMod.val_lt a
        by_contra hge
        have hval : a.val = m - 1 := by omega
        apply hne
        rw [← hval, ZMod.natCast_zmod_val]
      set S_dir : Finset (TorusSite m) :=
        match dir with
        | .time => S_1d ×ˢ (Finset.univ : Finset (ZMod m))
        | .space => (Finset.univ : Finset (ZMod m)) ×ˢ S_1d
      set step_dir : TorusSite m := match dir with | .time => stepX m | .space => stepY m
      have hS_card : S_dir.card = m * (m - 1) := by
        cases dir with
        | time =>
          dsimp only [S_dir]
          rw [Finset.card_product, hS_1d_card, Finset.card_univ, ZMod.card, mul_comm]
        | space =>
          dsimp only [S_dir]
          rw [Finset.card_product, hS_1d_card, Finset.card_univ, ZMod.card]
      have hterm_int : ∀ x : TorusSite m, Integrable (fun V : TorusConfig M m => φ (V x) (V (x + step_dir))) ν_m := by
        intro x
        have hm : Measurable (fun V : TorusConfig M m => φ (V x) (V (x + step_dir))) :=
          measurable_uncurry_comp hφ_meas (measurable_eval_torus M m x)
            (measurable_eval_torus M m (x + step_dir))
        rcases hφ_bdd with ⟨Cφ, hCφ⟩
        exact (integrable_const (max 0 Cφ)).mono' hm.aestronglyMeasurable
          (Filter.Eventually.of_forall fun V => by
            rw [Real.norm_eq_abs]; exact le_trans (hCφ _ _) (le_max_right _ _))
      have hsum_int : Integrable (fun V => torusCappedChordSum M t V) ν_m := by
        rcases hB_bdd with ⟨MB, hMB⟩
        refine (integrable_const (8 * (m : ℝ) ^ 2 * (M.repDim : ℝ))).mono'
          (measurable_torusCappedChordSum M m t).aestronglyMeasurable
          (Filter.Eventually.of_forall fun V => ?_)
        have hsum_nn : 0 ≤ torusCappedChordSum M t V := by
          unfold torusCappedChordSum
          exact Finset.sum_nonneg fun x _ => add_nonneg (hφ_nn _ _) (hφ_nn _ _)
        rw [Real.norm_of_nonneg hsum_nn]
        have hle_sq : torusCappedChordSum M t V ≤ torusSqChordEnergy M V := by
          unfold torusCappedChordSum torusSqChordEnergy
          exact Finset.sum_le_sum fun x _ => add_le_add (min_le_left _ _) (min_le_left _ _)
        exact le_trans hle_sq (torusSqChordEnergy_bounds M m V).2
      have hpt_sum_le : ∀ V : TorusConfig M m,
          ∑ x ∈ S_dir, φ (V x) (V (x + step_dir)) ≤ torusCappedChordSum M t V := by
        intro V
        unfold torusCappedChordSum torusEdgeChord
        calc ∑ x ∈ S_dir, φ (V x) (V (x + step_dir))
            ≤ ∑ x : TorusSite m, φ (V x) (V (x + step_dir)) :=
              Finset.sum_le_univ_sum_of_nonneg fun x => hφ_nn _ _
          _ ≤ ∑ x : TorusSite m,
                (min (M.chordDist (V x) (V (x + stepX m)) ^ 2)
                    (t * M.chordDist (V x) (V (x + stepX m))) +
                 min (M.chordDist (V x) (V (x + stepY m)) ^ 2)
                    (t * M.chordDist (V x) (V (x + stepY m)))) := by
              refine Finset.sum_le_sum fun x _ => ?_
              cases dir with
              | time =>
                dsimp only [step_dir, φ]
                linarith [hφ_nn (V x) (V (x + stepY m))]
              | space =>
                dsimp only [step_dir, φ]
                linarith [hφ_nn (V x) (V (x + stepX m))]
      have hint_sum_le :
          ((m : ℝ) * ((m : ℝ) - 1)) * I_cap ≤ ∫ V, torusCappedChordSum M t V ∂ν_m := by
        have h1 := integral_mono (integrable_finsetSum S_dir fun x _ => hterm_int x) hsum_int hpt_sum_le
        rw [integral_finsetSum S_dir fun x _ => hterm_int x] at h1
        have hkern_eq :
            iterateBlockKernelsTraj B.L B.oneStepBlockKernel m
              (fun r => (Nat.rec β (fun k bk =>
                let Hj := blockHj M B.L H (N - k)
                bk + B.alpha k + B.kappa_seq k / bk + B.delta_rem k Hj bk) : ℕ → ℝ) (N - 1 - r)) N =
            K_m := by
          dsimp only [K_m, BlockClosureExternalInputs.iteratedBlockKernel]
          have hfun_b : (fun r => (Nat.rec β (fun k bk =>
              let Hj := blockHj M B.L H (N - k)
              bk + B.alpha k + B.kappa_seq k / bk + B.delta_rem k Hj bk) : ℕ → ℝ) (N - 1 - r)) =
              fun r => blockCouplingSeq M B β H N (N - 1 - r) :=
            funext fun r => congrFun (blockCouplingSeq_eq_rec M B β H N) (N - 1 - r)
          rw [hfun_b]
        have heach : ∀ x ∈ S_dir, ∫ V, φ (V x) (V (x + step_dir)) ∂ν_m = I_cap := by
          intro x hx
          cases dir with
          | time =>
            have hx_cond : x.1.val + 1 < m := hS_1d_mem x.1 (Finset.mem_product.mp hx).1
            have hmarg := B.iterated_block_edge_marginal m β H N μ .time hm_adm hTrans x hx_cond
              φ hφ_meas hφ_bdd
            dsimp only at hmarg
            rw [hkern_eq] at hmarg
            exact hmarg
          | space =>
            have hx_cond : x.2.val + 1 < m := hS_1d_mem x.2 (Finset.mem_product.mp hx).2
            have hmarg := B.iterated_block_edge_marginal m β H N μ .space hm_adm hTrans x hx_cond
              φ hφ_meas hφ_bdd
            dsimp only at hmarg
            rw [hkern_eq] at hmarg
            exact hmarg
        rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul, hS_card] at h1
        have hcast : ((m * (m - 1) : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        rwa [hcast] at h1
      have hB_int_eq : ∫ V, B_fun V ∂ν_m = B.cW * H * ∫ V, torusCappedChordSum M t V ∂ν_m :=
        integral_const_mul _ _
      have hn_eq : (n : ℝ) = ((B.L ^ N : ℕ) : ℝ) * (m : ℝ) := by
        dsimp only [n]
        rw [torusDim_eq_mul_pow, Nat.cast_mul, mul_comm]
      have hB_ge : B.cW * H * ((m : ℝ) * ((m : ℝ) - 1)) * I_cap ≤ ∫ V, B_fun V ∂ν_m := by
        rw [hB_int_eq, mul_assoc]
        exact mul_le_mul_of_nonneg_left hint_sum_le (by positivity)
      rw [hn_eq] at hlb
      have hlogZ' : -(CZ * Real.log H + B.CW) * (m : ℝ) ^ 2 ≤ Real.log Z_m := hlogZ
      have hCW_log : 2 * B.CW * (m : ℝ) ^ 2 ≤ 2 * B.CW * Real.log H * (m : ℝ) ^ 2 := by
        have h1 : 0 ≤ 2 * B.CW * (m : ℝ) ^ 2 := by positivity
        nlinarith only [hlogH_ge1, h1]
      linarith only [hlb, hlogZ', hB_ge, hCW_log]
    -- Step 3: Send m = 2^p → ∞ to eliminate the boundary O(1/m) term
    have hI_cap_le : B.cW * H * I_cap ≤ (CZ + 2 * B.CW) * Real.log H := by
      by_contra hgt
      push Not at hgt
      set δ : ℝ := B.cW * H * I_cap - (CZ + 2 * B.CW) * Real.log H
      have hδ_pos : 0 < δ := by linarith
      set R_const : ℝ := (CZ + 2 * B.CW) * Real.log H +
        12 * (M.repDim : ℝ) * β * ((B.L ^ N : ℕ) : ℝ)
      set p_adm : ℕ := Nat.ceil (B.C_adm * (Nat.ceil ((Real.log β) ^ 2) : ℝ)) + 1
      set p : ℕ := max 2 (max p_adm (Nat.ceil (max 0 R_const / δ) + 2))
      have hp2 : 2 ≤ p := le_max_left _ _
      set m : ℕ := 2 ^ p
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hp_lt_m : p < m := Nat.lt_two_pow_self
      have hm_size : B.C_adm * (Nat.ceil ((Real.log β) ^ 2) : ℝ) ≤ (m : ℝ) := by
        have h1 : p_adm ≤ p := le_trans (le_max_left _ _) (le_max_right _ _)
        have h2 : B.C_adm * (Nat.ceil ((Real.log β) ^ 2) : ℝ) ≤ (p_adm : ℝ) := by
          dsimp only [p_adm]; push_cast; linarith [Nat.le_ceil (B.C_adm * (Nat.ceil ((Real.log β) ^ 2) : ℝ))]
        have h3 : (p_adm : ℝ) < (m : ℝ) := by exact_mod_cast lt_of_le_of_lt h1 hp_lt_m
        linarith
      have hbound_p := hKL_m p hp2 hm_size
      dsimp only at hbound_p
      -- Divide by m > 0: (m - 1) * δ ≤ R_const
      have hstep : ((m : ℝ) - 1) * δ ≤ R_const := by
        have hmul : (m : ℝ) * (((m : ℝ) - 1) * δ) ≤ (m : ℝ) * R_const := by
          have hm_cast : ((2 ^ p : ℕ) : ℝ) = (m : ℝ) := rfl
          dsimp only [δ, R_const]
          linarith only [hbound_p, hm_cast]
        exact le_of_mul_le_mul_left hmul hm_pos
      have hm_gt : max 0 R_const / δ + 1 < (m : ℝ) := by
        have h1 : (Nat.ceil (max 0 R_const / δ) + 2 : ℕ) ≤ p :=
          le_trans (le_max_right _ _) (le_max_right _ _)
        have h2 : max 0 R_const / δ ≤ (Nat.ceil (max 0 R_const / δ) : ℝ) := Nat.le_ceil _
        have h3 : ((Nat.ceil (max 0 R_const / δ) + 2 : ℕ) : ℝ) < (m : ℝ) := by
          exact_mod_cast lt_of_le_of_lt h1 hp_lt_m
        push_cast at h3
        linarith
      have hmul_gt : max 0 R_const < ((m : ℝ) - 1) * δ := by
        have h1 : max 0 R_const / δ < (m : ℝ) - 1 := by linarith
        exact (div_lt_iff₀ hδ_pos).mp h1
      have hR_le : R_const ≤ max 0 R_const := le_max_right _ _
      linarith
    -- Step 4: Combine hsq_le_cap and hI_cap_le
    have hI_le_div : I_cap ≤ (CZ + 2 * B.CW) * Real.log H / (B.cW * H) :=
      (le_div_iff₀ (mul_pos hcW_pos hH_pos)).mpr (by linarith)
    calc terminalSqEdgeExpect M B μ β H N dir
        ≤ D * t⁻¹ * I_cap := hsq_le_cap
      _ ≤ D * t⁻¹ * ((CZ + 2 * B.CW) * Real.log H / (B.cW * H)) :=
          mul_le_mul_of_nonneg_left hI_le_div (by positivity)
      _ = (D * (CZ + 2 * B.CW) / B.cW) * Real.log H / (H * t) := by
          field_simp [ne_of_gt hcW_pos, ne_of_gt hH_pos, ne_of_gt ht_pos]
      _ ≤ Cent * Real.log H / (H * t) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          dsimp only [Cent]; linarith
  · -- Part 2: Asymptotic decay as H → ∞
    intro η hη
    have hP_pos : 0 < B.P := by linarith [B.hP]
    set C_cut : ℝ := ((4 * B.P) ^ B.P) ^ (4 : ℝ)
    set H₁ : ℝ := max (max B.H0 C_cut) ((Cent / η) ^ 2)
    refine ⟨H₁, le_trans (le_max_left _ _) (le_max_left _ _), fun H hH => ?_⟩
    have hH_H0 : B.H0 ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH
    have hH_cut : C_cut ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH
    have hH_eta : (Cent / η) ^ 2 ≤ H := le_trans (le_max_right _ _) hH
    have hH8 : 8 ≤ H := le_trans B.hH0 hH_H0
    have hH_pos : 0 < H := by linarith
    have hlogH_ge1 : 1 ≤ Real.log H := by
      have hexp1 : Real.exp 1 ≤ 8 := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log H := Real.log_le_log (Real.exp_pos 1) (by linarith)
    have hlogH_pos : 0 < Real.log H := by linarith
    have ht_pos : 0 < terminalCutoff B.P H := by
      unfold terminalCutoff
      exact mul_pos (Real.rpow_pos_of_pos hH_pos _) (Real.rpow_pos_of_pos hlogH_pos _)
    have ht_le1 : terminalCutoff B.P H ≤ 1 := by
      unfold terminalCutoff
      set ε : ℝ := 1 / (4 * B.P)
      have hε_pos : 0 < ε := by dsimp only [ε]; positivity
      have hlog_le : Real.log H ≤ H ^ ε / ε := Real.log_le_rpow_div (le_of_lt hH_pos) hε_pos
      have hlog_le' : Real.log H ≤ (4 * B.P) * H ^ ε := by
        have heq : H ^ ε / ε = (4 * B.P) * H ^ ε := by
          dsimp only [ε]; field_simp [ne_of_gt hP_pos]
        rwa [heq] at hlog_le
      have hpow_le : (Real.log H) ^ B.P ≤ ((4 * B.P) * H ^ ε) ^ B.P :=
        Real.rpow_le_rpow (le_of_lt hlogH_pos) hlog_le' (le_of_lt hP_pos)
      rw [Real.mul_rpow (by positivity) (le_of_lt (Real.rpow_pos_of_pos hH_pos _)),
          ← Real.rpow_mul (le_of_lt hH_pos)] at hpow_le
      have hεP : ε * B.P = (1 / 4 : ℝ) := by dsimp only [ε]; field_simp [ne_of_gt hP_pos]
      rw [hεP] at hpow_le
      have h4P_pos : 0 < (4 * B.P) ^ B.P := Real.rpow_pos_of_pos (by positivity) _
      have hcut_pow : (4 * B.P) ^ B.P ≤ H ^ (1 / 4 : ℝ) := by
        calc (4 * B.P) ^ B.P
            = (((4 * B.P) ^ B.P) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_mul (le_of_lt h4P_pos)]; norm_num
          _ ≤ H ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (le_of_lt (Real.rpow_pos_of_pos h4P_pos _)) hH_cut (by norm_num)
      calc H ^ (-(1 / 2 : ℝ)) * (Real.log H) ^ B.P
          ≤ H ^ (-(1 / 2 : ℝ)) * ((4 * B.P) ^ B.P * H ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow_le (le_of_lt (Real.rpow_pos_of_pos hH_pos _))
        _ ≤ H ^ (-(1 / 2 : ℝ)) * (H ^ (1 / 4 : ℝ) * H ^ (1 / 4 : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.rpow_pos_of_pos hH_pos _))
            exact mul_le_mul_of_nonneg_right hcut_pow (le_of_lt (Real.rpow_pos_of_pos hH_pos _))
        _ = H ^ (-(1 / 2 : ℝ) + ((1 / 4 : ℝ) + (1 / 4 : ℝ))) := by
            rw [← Real.rpow_add hH_pos, ← Real.rpow_add hH_pos]
        _ = 1 := by norm_num
    have hdecay : Cent * Real.log H / (H * terminalCutoff B.P H) ≤ η := by
      have hlogP_ge : Real.log H ≤ (Real.log H) ^ B.P := by
        calc Real.log H = (Real.log H) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (Real.log H) ^ B.P := Real.rpow_le_rpow_of_exponent_le hlogH_ge1 (by linarith [B.hP])
      have hH_half : H * H ^ (-(1 / 2 : ℝ)) = Real.sqrt H := by
        rw [Real.sqrt_eq_rpow]
        calc H * H ^ (-(1 / 2 : ℝ)) = H ^ (1 : ℝ) * H ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
          _ = H ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add hH_pos _ _).symm
          _ = H ^ (1 / 2 : ℝ) := by norm_num
      have hden_ge : Real.sqrt H * Real.log H ≤ H * terminalCutoff B.P H := by
        unfold terminalCutoff
        rw [← mul_assoc, hH_half]
        exact mul_le_mul_of_nonneg_left hlogP_ge (Real.sqrt_nonneg H)
      have hsqrt_ge : Cent / η ≤ Real.sqrt H := by
        calc Cent / η = Real.sqrt ((Cent / η) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt H := Real.sqrt_le_sqrt hH_eta
      have hsqrt_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH_pos
      calc Cent * Real.log H / (H * terminalCutoff B.P H)
          ≤ Cent * Real.log H / (Real.sqrt H * Real.log H) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hsqrt_pos hlogH_pos) hden_ge
        _ = Cent / Real.sqrt H := by field_simp [ne_of_gt hlogH_pos, ne_of_gt hsqrt_pos]
        _ ≤ η := by
            rw [div_le_iff₀ hsqrt_pos]
            have := (div_le_iff₀ hη).mp hsqrt_ge
            linarith
    exact ⟨ht_pos, ht_le1, hdecay⟩

end PCMMassGap.Proofs
