-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSpinsCalc30B
import Mathlib

/-!
# Section 3, the gas of one step: the frozen angle along a moved output spin

The angle of a frozen spin `u` relative to its block spin `V`, with a smooth cutoff at `ρ`, is a smooth function of
`V`: the cutoff vanishes long before the edge of the chart. Its derivatives have the size `ρ`.
-/

@[expose] public section

namespace PCMMassGap

namespace LogCurve

open scoped BigOperators Matrix ContDiff Topology
open Classical Filter

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The coordinates of `g`, cut off smoothly at `ρ`. -/
noncomputable def spinFrz (ch : LieChart M T) (ρ : ℝ) (g : M.G) (a : Fin M.dim) : ℝ :=
  if g ∈ ch.W₀ then StepModel.angleCut ρ (ch.psi g) * ch.psi g a else 0

/-- A vector times its cutoff at `1`. -/
noncomputable def spinCutVec (d : ℕ) (z : Fin d → ℝ) : Fin d → ℝ := StepModel.angleCut 1 z • z

lemma spin_angleCut_scale {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (z : Fin d → ℝ) :
    StepModel.angleCut ρ z = StepModel.angleCut 1 (ρ⁻¹ • z) := by
  unfold StepModel.angleCut
  congr 2
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  field_simp

lemma spin_cutVec_scale {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (z : Fin d → ℝ) :
    StepModel.angleCut ρ z • z = ρ • spinCutVec d (ρ⁻¹ • z) := by
  unfold spinCutVec
  rw [spin_angleCut_scale hρ, smul_smul, smul_smul]
  congr 1
  field_simp

lemma spin_angleCut_nonneg {d : ℕ} (ρ : ℝ) (z : Fin d → ℝ) : 0 ≤ StepModel.angleCut ρ z :=
  Real.smoothTransition.nonneg _

lemma spin_angleCut_le_one {d : ℕ} (ρ : ℝ) (z : Fin d → ℝ) : StepModel.angleCut ρ z ≤ 1 :=
  Real.smoothTransition.le_one _

lemma spin_angleCut_eq_zero {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {z : Fin d → ℝ} (h : 2 * ρ < ‖z‖) :
    StepModel.angleCut ρ z = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h1 : ∃ a, 2 * ρ < |z a| := by
    by_contra hcon
    push Not at hcon
    exact absurd ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => by
      rw [Real.norm_eq_abs]; exact hcon a) (not_le.mpr h)
  obtain ⟨a, ha⟩ := h1
  have h2 : z a ^ 2 ≤ ∑ a, z a ^ 2 := Finset.single_le_sum (f := fun a => z a ^ 2) (fun a _ => sq_nonneg _)
    (Finset.mem_univ a)
  have h3 : (2 * ρ) ^ 2 ≤ z a ^ 2 := by
    rw [← sq_abs (z a)]; exact pow_le_pow_left₀ (by positivity) ha.le 2
  rw [sub_nonpos, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg ρ]

lemma spin_cut_norm_le {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (z : Fin d → ℝ) : ‖StepModel.angleCut ρ z • z‖ ≤ 2 * ρ := by
  by_cases h : 2 * ρ < ‖z‖
  · rw [spin_angleCut_eq_zero hρ h, zero_smul, norm_zero]; positivity
  · rw [norm_smul, Real.norm_of_nonneg (spin_angleCut_nonneg _ _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (spin_angleCut_le_one _ _)).trans (not_lt.mp h)

lemma spin_frz_eq (ch : LieChart M T) (ρ : ℝ) {g : M.G} (hg : g ∈ ch.W₀) :
    spinFrz ch ρ g = StepModel.angleCut ρ (ch.psi g) • ch.psi g := by
  funext a; unfold spinFrz; rw [ite_eq_left hg]; rfl

/-- A frozen angle is at most twice its cutoff. -/
lemma spin_frz_le (ch : LieChart M T) {ρ : ℝ} (hρ : 0 < ρ) (g : M.G) : ‖spinFrz ch ρ g‖ ≤ 2 * ρ := by
  by_cases hg : g ∈ ch.W₀
  · rw [spin_frz_eq ch ρ hg]; exact spin_cut_norm_le hρ _
  · have h1 : spinFrz ch ρ g = 0 := by funext a; unfold spinFrz; rw [ite_eq_right hg]; rfl
    rw [h1, norm_zero]; positivity

lemma spin_contDiff_cutVec (d : ℕ) : ContDiff ℝ 8 (spinCutVec d) := by
  have h1 : ContDiff ℝ 8 fun z : Fin d → ℝ => StepModel.angleCut 1 z := by
    have h2 : ContDiff ℝ 8 Real.smoothTransition := Real.smoothTransition.contDiff (n := 8)
    refine h2.comp (contDiff_const.sub (ContDiff.div_const (ContDiff.sum fun a _ => ?_) _))
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) a).contDiff.pow 2
  exact h1.smul contDiff_id

lemma spin_cutVec_bound (d : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ j ≤ 8, ∀ z, ‖iteratedFDeriv ℝ j (spinCutVec d) z‖ ≤ C := by
  have hsupp : HasCompactSupport (spinCutVec d) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin d → ℝ) 2) fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    by_contra h
    push Not at h
    refine hz ?_
    unfold spinCutVec
    rw [spin_angleCut_eq_zero one_pos (by linarith), zero_smul]
  have hbd : ∀ k : ℕ, ∃ B : ℝ, k ≤ 8 → ∀ z, ‖iteratedFDeriv ℝ k (spinCutVec d) z‖ ≤ B := fun k => by
    by_cases hk : k ≤ 8
    · obtain ⟨B, hB⟩ := ((spin_contDiff_cutVec d).continuous_iteratedFDeriv (m := k)
        (by exact_mod_cast hk)).bounded_above_of_compact_support (hsupp.iteratedFDeriv (𝕜 := ℝ) k)
      exact ⟨B, fun _ => hB⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose B hB using hbd
  obtain ⟨C, hC1, hC⟩ := spin_common B
  exact ⟨C, hC1, fun j hj z => (hB j hj z).trans (hC j hj)⟩

/-- **The frozen angle along a moved output spin.** -/
theorem spin_exists_frz_along (hT : IsLieFrame M T) (ch : LieChart M T) : ∃ C ρ₀ : ℝ, 1 ≤ C ∧ 0 < ρ₀ ∧
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (J : E →L[ℝ] (Fin M.dim → ℝ)) (g : M.G) (ρ D : ℝ),
      0 < ρ → ρ ≤ ρ₀ → 0 ≤ D → ‖J‖ ≤ D * ρ →
      ContDiffAt ℝ 8 (fun θ => spinFrz ch ρ (g * (expG M T (J θ))⁻¹)) 0 ∧ ∀ i ≤ 8,
        ‖iteratedFDeriv ℝ i (fun θ => spinFrz ch ρ (g * (expG M T (J θ))⁻¹)) 0‖ ≤ (C * D) ^ i * (C * ρ) := by
  obtain ⟨r, hr, hsm, -⟩ := exists_ball_logThree hT ch
  obtain ⟨C₀, hC₀1, hC₀⟩ := spin_cutVec_bound M.dim
  set r₁ := min (r / 2) (ch.r₀ / 2) with hr₁
  have hr₁0 : 0 < r₁ := lt_min (by positivity) (half_pos ch.r₀_pos)
  -- the chart in coordinates
  let P : EuclideanSpace ℝ (Fin M.dim) →L[ℝ] (Fin M.dim → ℝ) :=
    ((EuclideanSpace.equiv (Fin M.dim) ℝ) : EuclideanSpace ℝ (Fin M.dim) →L[ℝ] (Fin M.dim → ℝ))
  let lg : Three M → Fin M.dim → ℝ := P ∘ logThree ch
  have hlg : ∀ p : Three M, lg p = ch.psi (expG M T p.1 * expG M T p.2.1 * (expG M T p.2.2)⁻¹) := fun p => rfl
  have hlgs : ContDiffOn ℝ 8 lg (Metric.ball (0 : Three M) r) := P.contDiff.comp_contDiffOn hsm
  let base : (Fin M.dim → ℝ) → Three M := fun ζ => (ζ, 0, 0)
  have hbase : Continuous base := continuous_id.prodMk continuous_const
  have hin : ∀ ζ ∈ Metric.closedBall (0 : Fin M.dim → ℝ) r₁, base ζ ∈ Metric.ball (0 : Three M) r := by
    intro ζ hζ
    rw [mem_closedBall_zero_iff] at hζ
    have h1 : ‖base ζ‖ = ‖ζ‖ := by
      simp only [base, Prod.norm_def, norm_zero, max_self, max_eq_left (norm_nonneg ζ)]
    rw [mem_ball_zero_iff, h1]
    have := min_le_left (r / 2) (ch.r₀ / 2)
    linarith
  have hbd : ∀ k : ℕ, ∃ B : ℝ, k ≤ 8 → ∀ ζ ∈ Metric.closedBall (0 : Fin M.dim → ℝ) r₁,
      ‖iteratedFDeriv ℝ k lg (base ζ)‖ ≤ B := by
    intro k
    by_cases hk : k ≤ 8
    · have h1 : ContinuousOn (iteratedFDerivWithin ℝ k lg (Metric.ball (0 : Three M) r))
          (Metric.ball (0 : Three M) r) :=
        hlgs.continuousOn_iteratedFDerivWithin (by exact_mod_cast hk) Metric.isOpen_ball.uniqueDiffOn
      obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Fin M.dim → ℝ) r₁).exists_bound_of_continuousOn
        (h1.comp hbase.continuousOn hin)
      refine ⟨B, fun _ ζ hζ => ?_⟩
      rw [← iteratedFDerivWithin_of_isOpen k Metric.isOpen_ball (hin ζ hζ)]
      exact hB ζ hζ
    · exact ⟨0, fun h => absurd h hk⟩
  choose B hB using hbd
  obtain ⟨C₁, hC₁1, hC₁⟩ := spin_common B
  have h8 : ∀ i ≤ 8, (i.factorial : ℝ) ≤ (8 : ℕ).factorial := fun i hi => by
    exact_mod_cast Nat.factorial_le hi
  have h81 : (1 : ℝ) ≤ (8 : ℕ).factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero 8)
  set f8 : ℝ := ((8 : ℕ).factorial : ℝ) with hf8
  have hf80 : 0 < f8 := by linarith
  have hC₀0 : 0 < C₀ := by linarith
  have hC₁0 : 0 < C₁ := by linarith
  refine ⟨f8 * C₀ + C₁, min 1 (r₁ / 2), by nlinarith, by positivity, fun {E} _ _ J g ρ D hρ hρ₀ hD hJ => ?_⟩
  have hρ1 : ρ ≤ 1 := hρ₀.trans (min_le_left _ _)
  have hρr : 2 * ρ ≤ r₁ := by have := hρ₀.trans (min_le_right _ _); linarith
  set f : E → Fin M.dim → ℝ := fun θ => spinFrz ch ρ (g * (expG M T (J θ))⁻¹) with hf
  have hγ : Continuous fun θ : E => g * (expG M T (J θ))⁻¹ :=
    continuous_const.mul (ch.exp_cont.comp J.continuous).inv
  have hγ0 : g * (expG M T (J 0))⁻¹ = g := by rw [map_zero, expG_zero, inv_one, mul_one]
  let Kc : Set M.G := expG M T '' Metric.closedBall (0 : Fin M.dim → ℝ) r₁
  have hKc : IsClosed Kc := ((isCompact_closedBall _ _).image ch.exp_cont).isClosed
  by_cases hg : g ∈ Kc
  · -- the angle is in the region of the chart
    obtain ⟨ζ, hζ, rfl⟩ := hg
    have hζr : ζ ∈ Metric.ball (0 : Fin M.dim → ℝ) ch.r₀ := by
      rw [mem_closedBall_zero_iff] at hζ
      rw [mem_ball_zero_iff]
      have := min_le_right (r / 2) (ch.r₀ / 2)
      linarith [ch.r₀_pos]
    let J' : E →L[ℝ] Three M := (0 : E →L[ℝ] (Fin M.dim → ℝ)).prod ((0 : E →L[ℝ] (Fin M.dim → ℝ)).prod J)
    have hJ' : ‖J'‖ ≤ D * ρ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun θ => ?_
      have h1 : ‖J' θ‖ = ‖J θ‖ := by
        change ‖((0, (0, J θ)) : Three M)‖ = _
        simp only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg (J θ))]
      rw [h1]
      exact (J.le_opNorm θ).trans (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))
    let lt : Three M → Fin M.dim → ℝ := fun p => lg (base ζ + p)
    have hlt : ContDiffAt ℝ 8 lt (J' 0) := by
      have h1 : ContDiffAt ℝ 8 lg (base ζ + J' 0) := by
        rw [map_zero, add_zero]; exact hlgs.contDiffAt (Metric.isOpen_ball.mem_nhds (hin ζ hζ))
      exact h1.comp (J' 0) (contDiff_const.add contDiff_id).contDiffAt
    have hlJ : ∀ θ, lt (J' θ) = ch.psi (expG M T ζ * (expG M T (J θ))⁻¹) := fun θ => by
      have h1 : base ζ + J' θ = (ζ, 0, J θ) := by
        change ((ζ, 0, 0) : Three M) + (0, (0, J θ)) = _
        simp only [Prod.mk_add_mk, add_zero, zero_add]
      change lg (base ζ + J' θ) = _
      rw [h1, hlg]
      simp only [expG_zero, mul_one]
    let v : E → Fin M.dim → ℝ := ρ⁻¹ • (lt ∘ J')
    have hinner : ContDiffAt ℝ 8 (lt ∘ J') 0 := hlt.comp 0 J'.contDiff.contDiffAt
    have hv : ContDiffAt ℝ 8 v 0 := hinner.const_smul ρ⁻¹
    have hev : f =ᶠ[𝓝 0] ρ • (spinCutVec M.dim ∘ v) := by
      have h1 : ∀ᶠ θ in 𝓝 (0 : E), expG M T ζ * (expG M T (J θ))⁻¹ ∈ ch.W₀ := by
        refine hγ.continuousAt.eventually_mem (ch.W₀_open.mem_nhds ?_)
        rw [hγ0]; exact (ch.psi_exp ζ hζr).1
      filter_upwards [h1] with θ hθ
      change spinFrz ch ρ _ = ρ • spinCutVec M.dim (ρ⁻¹ • lt (J' θ))
      rw [spin_frz_eq ch ρ hθ, hlJ, spin_cutVec_scale hρ]
    have hvD : ∀ j : ℕ, 1 ≤ j → j ≤ 8 → ‖iteratedFDeriv ℝ j v 0‖ ≤ (C₁ * D) ^ j := by
      intro j hj1 hj
      have h1 : ‖iteratedFDeriv ℝ j (lt ∘ J') 0‖ ≤ C₁ * (D * ρ) ^ j := by
        refine (spin_comp_linear J' hlt hj).trans ?_
        have h2 : iteratedFDeriv ℝ j lt (J' 0) = iteratedFDeriv ℝ j lg (base ζ) := by
          change iteratedFDeriv ℝ j (fun p => lg (base ζ + p)) (J' 0) = _
          rw [iteratedFDeriv_comp_add_left, map_zero, add_zero]
        rw [h2]
        exact mul_le_mul ((hB j hj ζ hζ).trans (hC₁ j hj)) (pow_le_pow_left₀ (norm_nonneg _) hJ' j)
          (by positivity) hC₁0.le
      change ‖iteratedFDeriv ℝ j (ρ⁻¹ • (lt ∘ J')) 0‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply (hinner.of_le (by exact_mod_cast hj)), norm_smul, norm_inv,
        Real.norm_of_nonneg hρ.le, inv_mul_le_iff₀ hρ]
      calc _ ≤ C₁ * (D * ρ) ^ j := h1
        _ ≤ C₁ ^ j * (D ^ j * ρ) := by
            rw [mul_pow]
            have h3 : ρ ^ j ≤ ρ := pow_le_of_le_one hρ.le hρ1 (by omega)
            have h4 : C₁ ≤ C₁ ^ j := le_self_pow₀ hC₁1 (by omega)
            gcongr
        _ = ρ * (C₁ * D) ^ j := by rw [mul_pow]; ring
    have hcomp : ContDiffAt ℝ 8 (spinCutVec M.dim ∘ v) 0 := (spin_contDiff_cutVec _).contDiffAt.comp 0 hv
    refine ⟨(hcomp.const_smul ρ).congr_of_eventuallyEq hev, fun i hi => ?_⟩
    rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_const_smul_apply (hcomp.of_le (by exact_mod_cast hi)),
      norm_smul, Real.norm_of_nonneg hρ.le]
    have h1 := norm_iteratedFDeriv_comp_le_at (spin_contDiff_cutVec M.dim).contDiffAt hv hi (C := C₀) (D := C₁ * D)
      (fun j hj => hC₀ j (hj.trans hi) _) fun j hj1 hj => hvD j hj1 (hj.trans hi)
    have h2 := h8 i hi
    calc ρ * ‖iteratedFDeriv ℝ i (spinCutVec M.dim ∘ v) 0‖ ≤ ρ * (f8 * C₀ * (C₁ * D) ^ i) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) hρ.le
          gcongr
      _ = (C₁ * D) ^ i * (f8 * C₀ * ρ) := by ring
      _ ≤ ((f8 * C₀ + C₁) * D) ^ i * ((f8 * C₀ + C₁) * ρ) := by
          have h3 : C₁ ≤ f8 * C₀ + C₁ := le_add_of_nonneg_left (by positivity)
          have h4 : f8 * C₀ ≤ f8 * C₀ + C₁ := le_add_of_nonneg_right hC₁0.le
          gcongr
  · -- the cutoff vanishes near this spin
    have hev : f =ᶠ[𝓝 0] fun _ => 0 := by
      have h1 : ∀ᶠ θ in 𝓝 (0 : E), g * (expG M T (J θ))⁻¹ ∈ Kcᶜ := by
        refine hγ.continuousAt.eventually_mem (hKc.isOpen_compl.mem_nhds ?_)
        rw [hγ0]; exact hg
      filter_upwards [h1] with θ hθ
      by_cases hW : g * (expG M T (J θ))⁻¹ ∈ ch.W₀
      · change spinFrz ch ρ _ = 0
        rw [spin_frz_eq ch ρ hW, spin_angleCut_eq_zero hρ, zero_smul]
        by_contra h2
        refine hθ ⟨ch.psi (g * (expG M T (J θ))⁻¹), ?_, (ch.exp_psi _ hW).2⟩
        rw [mem_closedBall_zero_iff]
        linarith [not_lt.mp h2]
      · funext a
        change spinFrz ch ρ _ a = 0
        unfold spinFrz
        rw [ite_eq_right hW]
    refine ⟨contDiffAt_const.congr_of_eventuallyEq hev, fun i _ => ?_⟩
    have h1 : iteratedFDeriv ℝ i (fun _ : E => (0 : Fin M.dim → ℝ)) 0 = 0 := by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · ext m; simp
      · rw [iteratedFDeriv_const_of_ne hi0.ne']; rfl
    rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, h1, norm_zero]
    positivity

end LogCurve

end PCMMassGap
