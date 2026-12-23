-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededGeom30B
public import PCMMassGap.Proofs.SectionThreeLogCurve30B
import Mathlib

/-!
# Section 3, families with seeds: the angle of a fixed spin

The spin `u x` is fixed and the output spin moves by `exp (∑ θ v)`. So the angle of `u x` relative to its block spin is
`log (exp ξ₀ exp (-w θ))` with `ξ₀` the angle at the start.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical

namespace SeeJet

variable {r : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a b C D D' : ℝ}

/-- Change of the size: the value has the size `a`, and the derivatives pay the rest with their rate. -/
lemma resize {f : (Fin r → ℝ) → F} (h : SeeJet f C D) (h0 : ‖f 0‖ ≤ a) (hC : 0 ≤ C) (hD : 0 ≤ D) (hCD : C * D ≤ a * D')
    (hDD : D ≤ D') : SeeJet f a D' := by
  refine ⟨h.1, fun hr j hj => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · simpa using h0
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    refine (h.2 hr _ hj).trans ?_
    calc C * D ^ (i + 1) = C * D * D ^ i := by ring
      _ ≤ a * D' * D' ^ i := mul_le_mul hCD (pow_le_pow_left₀ hD hDD i) (pow_nonneg hD i)
          ((mul_nonneg hC hD).trans hCD)
      _ = _ := by ring

/-- A linear function of the parameters. -/
lemma linear {f : (Fin r → ℝ) →L[ℝ] F} {c : ℝ} (hf : ‖f‖ ≤ c) (ha : 0 ≤ a) (hD : 0 ≤ D) (hc : c ≤ a * D) :
    SeeJet (fun θ => f θ) a D := by
  refine ⟨f.contDiff.contDiffAt, fun _ j _ => ?_⟩
  rcases j with _ | _ | j
  · simpa using ha
  · rw [norm_iteratedFDeriv_one, f.fderiv]
    simpa using hf.trans hc
  · have h2 : iteratedFDeriv ℝ (j + 2) (fun θ => f θ) 0 = 0 := by
      have h3 : iteratedFDeriv ℝ (j + 1) (fderiv ℝ fun θ => f θ) 0 = 0 := by
        have h4 : (fderiv ℝ fun θ => f θ) = fun _ => f := by funext θ; exact f.fderiv
        rw [h4, iteratedFDeriv_const_of_ne (by omega)]; rfl
      have h5 := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := fun θ => f θ) (x := (0 : Fin r → ℝ)) (n := j + 1)
      rw [h3, norm_zero] at h5
      exact norm_eq_zero.mp h5.symm
    rw [h2, norm_zero]; positivity

/-- Pairs of functions. -/
lemma prodMk {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {f : (Fin r → ℝ) → F₁} {g : (Fin r → ℝ) → F₂} (hf : SeeJet f a D) (hg : SeeJet g a D) :
    SeeJet (fun θ => (f θ, g θ)) a D := by
  refine ⟨hf.1.prodMk hg.1, fun hr j hj => ?_⟩
  have h1 : iteratedFDeriv ℝ j (fun θ => (f θ, g θ)) 0 =
      (iteratedFDeriv ℝ j f 0).prod (iteratedFDeriv ℝ j g 0) :=
    iteratedFDeriv_prodMk (hf.1.of_le (by exact_mod_cast hj)) (hg.1.of_le (by exact_mod_cast hj)) le_rfl
  rw [h1, ContinuousMultilinearMap.opNorm_prod]
  exact max_le (hf.2 hr j hj) (hg.2 hr j hj)

/-- One coordinate. -/
lemma apply {ι : Type*} [Fintype ι] {f : (Fin r → ℝ) → ι → ℝ} (h : SeeJet f a D) (i : ι) :
    SeeJet (fun θ => f θ i) a D := by
  have h1 := h.clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) (c := 1)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]; exact norm_le_pi_norm x i)
  simpa using h1

/-- All coordinates. -/
lemma pi {ι : Type*} [Fintype ι] {f : (Fin r → ℝ) → ι → ℝ} (h : ∀ i, SeeJet (fun θ => f θ i) a D) (ha : 0 ≤ a)
    (hD : 0 ≤ D) : SeeJet f a D := by
  have hc : ContDiffAt ℝ 8 f 0 := contDiffAt_pi.mpr fun i => (h i).1
  refine ⟨hc, fun hr j hj => ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _))).mpr fun i => ?_
  let π : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have h1 := π.iteratedFDeriv_comp_left hc (i := j) (by exact_mod_cast hj)
  have h2 : (iteratedFDeriv ℝ j f 0 m) i = iteratedFDeriv ℝ j (π ∘ f) 0 m := by rw [h1]; rfl
  rw [h2]
  exact ((iteratedFDeriv ℝ j (π ∘ f) 0).le_opNorm m).trans
    (mul_le_mul_of_nonneg_right ((h i).2 hr j hj) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

end SeeJet

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-- The exponent of a moved output spin as a linear function of the parameters. -/
noncomputable def seeLin {r d : ℕ} (w : Fin r → Fin d → ℝ) : (Fin r → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ∑ k, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) k).smulRight (w k)

lemma seeLin_apply {r d : ℕ} (w : Fin r → Fin d → ℝ) (θ : Fin r → ℝ) (a : Fin d) :
    seeLin w θ a = ∑ k, θ k * w k a := by simp [seeLin, Finset.sum_apply]

lemma seeLin_norm {r d : ℕ} {w : Fin r → Fin d → ℝ} {c : ℝ} (hc : 0 ≤ c) (hw : ∀ k, ∑ a, w k a ^ 2 ≤ c ^ 2) :
    ‖seeLin w‖ ≤ r * c := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun θ => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
  rw [seeLin_apply]
  have h1 : ∀ k, |w k a| ≤ c := fun k => abs_le_of_sq_le_sq
    ((Finset.single_le_sum (f := fun a => w k a ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ a)).trans (hw k)) hc
  calc ‖∑ k, θ k * w k a‖ ≤ ∑ k : Fin r, ‖θ‖ * c := (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by
        rw [norm_mul]; exact mul_le_mul (norm_le_pi_norm θ k) (h1 k) (norm_nonneg _) (norm_nonneg _))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **The logarithm of a fixed spin against a moving one**, with constants that depend on the chart only. -/
theorem see_log_jet (hT : IsLieFrame M T) (ch : LieChart M T) : ∃ r₁ C : ℝ, 0 < r₁ ∧ 1 ≤ C ∧
    ∀ (g₀ : M.G), g₀ ∈ ch.W₀ → ‖ch.psi g₀‖ ≤ r₁ → ∀ (r : ℕ) (w : Fin r → Fin M.dim → ℝ) (s : ℝ), 0 ≤ s →
      (∀ k, ∑ a, w k a ^ 2 ≤ s ^ 2) →
      SeeJet (fun θ : Fin r → ℝ => ch.psi (g₀ * (expG M T fun a => ∑ k, θ k * w k a)⁻¹)) C (C * s) := by
  obtain ⟨r₂, hr₂, hsm, -⟩ := LogCurve.exists_ball_logThree hT ch
  obtain ⟨C, hC0, hC⟩ := see_comp_compact Metric.isOpen_ball hsm
    (isCompact_closedBall (0 : LogCurve.Three M) (r₂ / 2)) (Metric.closedBall_subset_ball (by linarith))
  refine ⟨min (r₂ / 2) 1, C + 40320 * 2 * 8, lt_min (by linarith) one_pos, by linarith, ?_⟩
  intro g₀ hg₀ hψ r w s hs hw
  let f : (Fin r → ℝ) → LogCurve.Three M := fun θ => (ch.psi g₀, 0, seeLin w θ)
  have hf0 : f 0 = (ch.psi g₀, 0, 0) := by simp [f]
  let L : EuclideanSpace ℝ (Fin M.dim) →L[ℝ] (Fin M.dim → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin M.dim => ℝ).toContinuousLinearMap
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun a => PiLp.norm_apply_le x a
  have hform : (fun θ : Fin r → ℝ => ch.psi (g₀ * (expG M T fun a => ∑ k, θ k * w k a)⁻¹)) =
      fun θ => L (LogCurve.logThree ch (f θ)) := by
    funext θ
    have h1 : (fun a => ∑ k, θ k * w k a) = seeLin w θ := by funext a; rw [seeLin_apply]
    have h2 : expG M T (0 : Fin M.dim → ℝ) = 1 := expG_zero M T
    have h3 : L (LogCurve.logThree ch (f θ)) =
      ch.psi (expG M T (ch.psi g₀) * expG M T (0 : Fin M.dim → ℝ) * (expG M T (seeLin w θ))⁻¹) := rfl
    rw [h3, h1, (ch.exp_psi g₀ hg₀).2, h2, mul_one]
  rw [hform]
  suffices hkey : SeeJet (fun θ => LogCurve.logThree ch (f θ)) (C + 40320 * 2 * 8) ((C + 40320 * 2 * 8) * s) by
    simpa using hkey.clm L hL
  by_cases hr : r ≤ 8
  swap
  · -- only smoothness is claimed
    have hfc : ContDiffAt ℝ 8 f 0 := contDiffAt_const.prodMk (contDiffAt_const.prodMk (seeLin w).contDiff.contDiffAt)
    have hin : f 0 ∈ Metric.ball (0 : LogCurve.Three M) r₂ := by
      rw [hf0, mem_ball_zero_iff, Prod.norm_def, Prod.norm_def]
      simp only [norm_zero, max_self]
      exact max_lt (lt_of_le_of_lt (hψ.trans (min_le_left _ _)) (by linarith)) hr₂
    exact ⟨ContDiffAt.comp (g := LogCurve.logThree ch) (f := f) 0
      (hsm.contDiffAt (Metric.isOpen_ball.mem_nhds hin)) hfc, fun h => absurd h hr⟩
  have hj : SeeJet f 1 (8 * s) := by
    have h3 : SeeJet (fun θ => seeLin w θ) 1 (8 * s) := by
      refine SeeJet.linear (seeLin_norm hs hw) zero_le_one (by positivity) ?_
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hs
    exact (SeeJet.const _ (by positivity) (hψ.trans (min_le_right _ _))).prodMk
      ((SeeJet.const _ (by positivity) (by simp)).prodMk h3)
  have h4 := hC hj zero_le_one (by positivity) (by
    rw [hf0, mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def]
    simp only [norm_zero, max_self]
    exact max_le (hψ.trans (min_le_left _ _)) (by linarith))
  refine h4.mono hC0 (by linarith) (by positivity) ?_
  nlinarith

section

variable (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
  (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
  (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ)

/-- Consequences of the scales that are used many times. -/
lemma see_nums {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} {𝒟 : GasData M σ} (h : SeeReg K 𝒟) :
    10 ^ 6 ≤ 𝒟.ell ∧ 𝒟.ell ^ 100 ≤ 𝒟.p ∧ 1 ≤ 𝒟.p ∧ 1 ≤ (𝒟.R : ℝ) ∧ (𝒟.R : ℝ) ≤ 𝒟.ell ^ 3 ∧ 0 < 𝒟.t ∧ 0 < 𝒟.t' ∧
      𝒟.p + 1 ≤ Real.exp 𝒟.p ∧ (𝒟.R : ℝ) * 𝒟.t * 𝒟.ell ^ 2 ≤ 1 := by
  have h1 := h.ell_big
  have h0 : (1 : ℝ) ≤ 𝒟.ell := by linarith
  have h2 := h.p_lo
  have h3 : 1 ≤ 𝒟.p := (one_le_pow₀ h0).trans h2
  have hR3 : (𝒟.R : ℝ) ≤ 𝒟.ell ^ 3 := by
    refine h.R_hi.trans ?_
    calc 2 * 𝒟.ell ^ 2 ≤ 𝒟.ell * 𝒟.ell ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = _ := by ring
  have hR1 : 1 ≤ (𝒟.R : ℝ) := (one_le_pow₀ h0).trans h.R_lo
  have ht : 0 < 𝒟.t := by rw [h.t_eq]; exact mul_pos (Real.exp_pos _) (by linarith)
  refine ⟨h1, h2, h3, hR1, hR3, ht, by have := h.t_le; linarith, Real.add_one_le_exp _, ?_⟩
  have h4 : (𝒟.R : ℝ) * 𝒟.ell ^ 2 ≤ 𝒟.p := by
    calc (𝒟.R : ℝ) * 𝒟.ell ^ 2 ≤ 𝒟.ell ^ 3 * 𝒟.ell ^ 2 := mul_le_mul_of_nonneg_right hR3 (by positivity)
      _ = 𝒟.ell ^ 5 := by ring
      _ ≤ 𝒟.ell ^ 100 := pow_le_pow_right₀ h0 (by norm_num)
      _ ≤ _ := h2
  have h5 : 𝒟.p ^ 2 ≤ Real.exp (𝒟.ell / 100) := (pow_le_pow_right₀ h3 (by norm_num)).trans h.p_hi
  calc (𝒟.R : ℝ) * 𝒟.t * 𝒟.ell ^ 2 = Real.exp (-(𝒟.ell / 2)) * ((𝒟.R * 𝒟.ell ^ 2) * 𝒟.p) := by rw [h.t_eq]; ring
    _ ≤ Real.exp (-(𝒟.ell / 2)) * Real.exp (𝒟.ell / 100) := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ h5) (Real.exp_pos _).le
        rw [sq 𝒟.p]; exact mul_le_mul_of_nonneg_right h4 (by linarith)
    _ ≤ 1 := by rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by linarith)

include hT in
/-- **The angle of a fixed spin.** If the spin lies in the chart with a small angle, it stays there for small parameters, and
the angle has size at most `4 R t` and rate at most `exp p * B`. -/
theorem see_exc_jet : GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
    ∀ (X : Finset (TorusSite m)) (V : TorusConfig M m) (B : ℝ) (r : ℕ) (v : Fin r → TorusSite m → Fin M.dim → ℝ),
      𝒟.SeeMoveOk m X V B v → ∀ (u : TorusConfig M (m * 𝒟.L)) (x : TorusSite (m * 𝒟.L)),
      blockOfFine m 𝒟.L x ∈ X → 𝒟.SeeOnA m {x} V u →
        (∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), 𝒟.seeSpin m (moveCfg M 𝒟.T v θ V) u x ∈ 𝒟.chart.W₀) ∧
        SeeJet (fun θ : Fin r → ℝ => 𝒟.chart.psi (𝒟.seeSpin m (moveCfg M 𝒟.T v θ V) u x)) (4 * 𝒟.R * 𝒟.t)
          (Real.exp 𝒟.p * B) := by
  -- the constants of the chart are chosen before `H'`
  let c₁ : GasData M σ → ℝ := fun 𝒟 => if h : IsLieFrame M 𝒟.T then (see_log_jet h 𝒟.chart).choose⁻¹ else 0
  let c₂ : GasData M σ → ℝ := fun 𝒟 => if h : IsLieFrame M 𝒟.T then (see_log_jet h 𝒟.chart).choose_spec.choose else 0
  refine ((see_reg hT).and ((see_const c₁ fun _ _ _ _ _ _ _ => rfl).and
    (see_const c₂ fun _ _ _ _ _ _ _ => rfl))).mono ?_
  rintro 𝒟 ⟨hreg, h1, h2⟩ m _ hm X V B r v hv u x hxX hon
  obtain ⟨hl, -, hp1, hR1, -, ht0, ht'0, hpe, hRt⟩ := see_nums hreg
  simp only [c₁, c₂, hreg.frame, dite_true] at h1 h2
  obtain ⟨hr₁, hC, hlog⟩ := (see_log_jet hreg.frame 𝒟.chart).choose_spec.choose_spec
  set r₁ := (see_log_jet hreg.frame 𝒟.chart).choose
  set C := (see_log_jet hreg.frame 𝒟.chart).choose_spec.choose
  obtain ⟨hW, hψ⟩ := hon x (Finset.mem_singleton_self x)
  have hRt0 : 0 ≤ 𝒟.R * 𝒟.t := by positivity
  have hψn : ‖𝒟.chart.psi (𝒟.seeSpin m V u x)‖ ≤ 2 * (𝒟.R * 𝒟.t) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
    rw [Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h3 := Finset.single_le_sum (f := fun a => 𝒟.chart.psi (𝒟.seeSpin m V u x) a ^ 2)
      (fun a _ => sq_nonneg _) (Finset.mem_univ a)
    nlinarith [sq_nonneg (𝒟.R * 𝒟.t)]
  have hr₁' : 2 * (𝒟.R * 𝒟.t) ≤ r₁ := by
    have h4 : 1 ≤ 𝒟.ell * r₁ := by
      have := mul_le_mul_of_nonneg_right h1 hr₁.le
      rwa [inv_mul_cancel₀ hr₁.ne'] at this
    have h5 : 2 * (𝒟.R * 𝒟.t) * 𝒟.ell ≤ 1 := by
      have h6 : 𝒟.R * 𝒟.t * 𝒟.ell * 2 ≤ 𝒟.R * 𝒟.t * 𝒟.ell * 𝒟.ell :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < 𝒟.ell)
    linarith
  have hs : 0 ≤ 𝒟.t' * B := mul_nonneg ht'0.le (by linarith [hv.one_le])
  have hspin : ∀ θ : Fin r → ℝ, 𝒟.seeSpin m (moveCfg M 𝒟.T v θ V) u x =
      𝒟.seeSpin m V u x * (expG M 𝒟.T fun a => ∑ k, θ k * v k (blockOfFine m 𝒟.L x) a)⁻¹ := fun θ => by
    unfold GasData.seeSpin moveCfg
    rw [mul_inv_rev, mul_assoc]
  have hj := hlog _ hW (hψn.trans hr₁') r (fun k => v k (blockOfFine m 𝒟.L x)) (𝒟.t' * B) hs
    fun k => hv.dir k _ hxX
  have hfun : (fun θ : Fin r → ℝ => 𝒟.chart.psi (𝒟.seeSpin m (moveCfg M 𝒟.T v θ V) u x)) =
      fun θ => 𝒟.chart.psi (𝒟.seeSpin m V u x *
        (expG M 𝒟.T fun a => ∑ k, θ k * v k (blockOfFine m 𝒟.L x) a)⁻¹) := funext fun θ => by rw [hspin]
  have hmv0 : moveCfg M 𝒟.T v 0 V = V := moveCfg_zero v V
  refine ⟨?_, ?_⟩
  · have hcont : Continuous fun θ : Fin r → ℝ => 𝒟.seeSpin m (moveCfg M 𝒟.T v θ V) u x := by
      simp_rw [hspin]
      refine continuous_const.mul (Continuous.inv (𝒟.chart.exp_cont.comp ?_))
      exact continuous_pi fun a => continuous_finsetSum _ fun k _ => (continuous_apply k).mul continuous_const
    refine hcont.continuousAt.eventually (𝒟.chart.W₀_open.mem_nhds ?_)
    show 𝒟.seeSpin m (moveCfg M 𝒟.T v 0 V) u x ∈ _
    rw [hmv0]; exact hW
  · rw [hfun]
    refine hj.resize ?_ (by linarith) (by positivity) ?_ ?_
    · simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      rw [show (fun _ : Fin M.dim => (0 : ℝ)) = 0 from rfl, expG_zero, inv_one, mul_one]
      nlinarith
    · -- the constant of the chart is paid by the rate
      have hB : 0 ≤ B := by linarith [hv.one_le]
      have h6 : C * C ≤ Real.exp 𝒟.p := by
        have h7 : C * C ≤ 𝒟.ell ^ 100 := by
          calc C * C ≤ 𝒟.ell * 𝒟.ell := mul_le_mul h2 h2 (by linarith) (by linarith)
            _ = 𝒟.ell ^ 2 := by ring
            _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
        linarith [hreg.p_lo]
      calc C * (C * (𝒟.t' * B)) = C * C * (𝒟.t' * B) := by ring
        _ ≤ Real.exp 𝒟.p * (2 * 𝒟.t * B) :=
            mul_le_mul h6 (mul_le_mul_of_nonneg_right hreg.t'_le hB) hs (Real.exp_pos _).le
        _ ≤ Real.exp 𝒟.p * (4 * 𝒟.R * 𝒟.t * B) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hB) (Real.exp_pos _).le
            nlinarith
        _ = _ := by ring
    · have hB : 0 ≤ B := by linarith [hv.one_le]
      have h8 : C * 𝒟.t' ≤ Real.exp 𝒟.p := by
        have h9 : 𝒟.t' ≤ 1 := by
          have h10 : 𝒟.t * 𝒟.ell ≤ 1 := by
            calc 𝒟.t * 𝒟.ell = 1 * 𝒟.t * (𝒟.ell * 1) := by ring
              _ ≤ 𝒟.R * 𝒟.t * (𝒟.ell * 𝒟.ell) := by gcongr; linarith
              _ = 𝒟.R * 𝒟.t * 𝒟.ell ^ 2 := by ring
              _ ≤ 1 := hRt
          have h11 : 2 * 𝒟.t ≤ 1 := by nlinarith
          exact hreg.t'_le.trans h11
        have h12 : 𝒟.ell ≤ 𝒟.p := (le_self_pow₀ (by linarith) (by norm_num)).trans hreg.p_lo
        nlinarith
      calc C * (𝒟.t' * B) = C * 𝒟.t' * B := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h8 hB

end

end PCMMassGap
