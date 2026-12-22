-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvVertexBase30B
public import PCMMassGap.Proofs.SectionThreeGasSpinsFrz30B
import Mathlib

/-!
# Section 3, the gas of one step: the letter of a small vertex with its cutoff
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical Filter

/-- The cutoff at scale one is smooth. -/
lemma envx_contDiff_cut (d : ℕ) : ContDiff ℝ 8 fun z : Fin d → ℝ => StepModel.angleCut 1 z := by
  have h2 : ContDiff ℝ 8 Real.smoothTransition := Real.smoothTransition.contDiff (n := 8)
  refine h2.comp (contDiff_const.sub (ContDiff.div_const (ContDiff.sum fun a _ => ?_) _))
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) a).contDiff.pow 2

/-- The derivatives of the cutoff at scale one are bounded on a ball. -/
lemma envx_cut_bound (d : ℕ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ z : Fin d → ℝ, ‖z‖ ≤ 2 → ∀ j : ℕ, j ≤ 8 →
    ‖iteratedFDeriv ℝ j (fun z : Fin d → ℝ => StepModel.angleCut 1 z) z‖ ≤ K := by
  have h : ∀ k : ℕ, ∃ B : ℝ, k ≤ 8 → ∀ z ∈ Metric.closedBall (0 : Fin d → ℝ) 2,
      ‖iteratedFDeriv ℝ k (fun z : Fin d → ℝ => StepModel.angleCut 1 z) z‖ ≤ B := by
    intro k
    by_cases hk : k ≤ 8
    · obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Fin d → ℝ) 2).exists_bound_of_continuousOn
        ((envx_contDiff_cut d).continuous_iteratedFDeriv (m := k) (by exact_mod_cast hk)).continuousOn
      exact ⟨B, fun _ => hB⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose B hB using h
  obtain ⟨K, hK, hBK⟩ := LogCurve.spin_common B
  exact ⟨K, hK, fun z hz j hj => (hB j hj z (mem_closedBall_zero_iff.mpr hz)).trans (hBK j hj)⟩

/-- The cutoff of one angle. The ratio `S` of the size of the angle and the scale of the cutoff goes into the rate. -/
lemma envx_cut_jet (d : ℕ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ξ : E → Fin d → ℝ} {θ₀ : E} {D S ρ : ℝ}, 0 ≤ D → 1 ≤ S → 0 < ρ → EnvJet ξ θ₀ D (S * ρ) →
    ∑ a, ξ θ₀ a ^ 2 ≤ 2 * ρ ^ 2 → EnvJet (fun θ => StepModel.angleCut ρ (ξ θ)) θ₀ (K * S ^ 8 * D) 1 := by
  obtain ⟨K, hK, hb⟩ := envx_cut_bound d
  have h81 : (1 : ℝ) ≤ (8 : ℕ).factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero 8)
  refine ⟨(8 : ℕ).factorial * K, one_le_mul_of_one_le_of_one_le h81 hK, ?_⟩
  intro E _ _ ξ θ₀ D S ρ hD hS hρ hξ hin
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  have hu : EnvJet (fun θ => ρ⁻¹ • ξ θ) θ₀ D S := by
    have h1 := envv_jet_smul hD ρ⁻¹ hξ
    rwa [abs_of_pos (inv_pos.mpr hρ), mul_comm S ρ, inv_mul_cancel_left₀ hρ.ne'] at h1
  have hnorm : ‖ρ⁻¹ • ξ θ₀‖ ≤ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hρ).le, inv_mul_le_iff₀ hρ]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
    rw [Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h1 := Finset.single_le_sum (f := fun a => ξ θ₀ a ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ a)
    nlinarith [sq_nonneg ρ]
  have h1 := envv_jet_comp (g := fun z : Fin d → ℝ => StepModel.angleCut 1 z) (B := S ^ 8 * K) hD hS0
    (envx_contDiff_cut d).contDiffAt hu fun j hj =>
      mul_le_mul (pow_le_pow_right₀ hS hj) (hb _ hnorm j hj) (norm_nonneg _) (by positivity)
  have h2 : (fun θ => StepModel.angleCut ρ (ξ θ)) = fun θ => StepModel.angleCut 1 (ρ⁻¹ • ξ θ) :=
    funext fun θ => LogCurve.spin_angleCut_scale hρ _
  rw [h2]
  have h3 : (1 : ℝ) ≤ (8 : ℕ).factorial * (S ^ 8 * K) :=
    one_le_mul_of_one_le_of_one_le h81 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hS) hK)
  have h4 := envv_jet_unit hD h3 (by
    rw [Real.norm_of_nonneg (LogCurve.spin_angleCut_nonneg _ _)]
    exact LogCurve.spin_angleCut_le_one _ _) h1
  refine envv_jet_mono (by positivity) (le_of_eq (by ring)) le_rfl h4

/-- **The letter of a small vertex.** The cutoff of the angles is smooth at the scale `R t`, so it costs a power of the
ratio `S` of the size of the angles and `R t`, and the number of sites, for each derivative. -/
theorem envv_letter (M : PCMGroupRep) : ∃ r₂ C : ℝ, 0 < r₂ ∧ 1 ≤ C ∧ ∀ {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]
    (Reg : Finset (TorusSite (m * 𝒟.L))) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (θ₀ : E)
    (ξ : E → TorusSite (m * 𝒟.L) → Fin M.dim → ℝ) (w : E → ℝ) (D S a : ℝ), 0 ≤ D → 1 ≤ S → 0 < 𝒟.R * 𝒟.t →
    (∀ x ∈ Reg, EnvJet (fun θ => ξ θ x) θ₀ D (S * (𝒟.R * 𝒟.t))) →
    (∀ x ∈ Reg, ∑ a, ξ θ₀ x a ^ 2 ≤ 2 * (𝒟.R * 𝒟.t) ^ 2) → 0 < a → a ≤ r₂ → EnvJet w θ₀ D a →
    EnvJet (fun θ => Real.exp (-(𝒟.cutOn m Reg (ξ θ) * w θ)) - 1) θ₀ (C * S ^ 8 * (Reg.card + 1) * D) (C * a) := by
  obtain ⟨K, hK, hcut⟩ := envx_cut_jet M.dim
  obtain ⟨r₁, C₁, hr₁, hC₁, hlet⟩ := envv_jet_letter
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  refine ⟨r₁ / 256, K + C₁ * 256, by positivity, by linarith, ?_⟩
  intro σ 𝒟 m _ Reg E _ _ θ₀ ξ w D S a hD hS hR hξ hin ha har hw
  have hS8 : (1 : ℝ) ≤ S ^ 8 := one_le_pow₀ hS
  set D' := (K + C₁ * 256) * S ^ 8 * (Reg.card + 1) * D with hD'
  have hcard : (0 : ℝ) ≤ Reg.card := Nat.cast_nonneg _
  have hDD : D ≤ D' := by
    have h1 : 1 ≤ (K + C₁ * 256) * S ^ 8 * (Reg.card + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hS8) (by linarith)
    exact le_mul_of_one_le_left hD h1
  have hD'0 : 0 ≤ D' := hD.trans hDD
  have h1 : EnvJet (fun θ => 𝒟.cutOn m Reg (ξ θ)) θ₀ D' 1 := by
    have h2 := envv_jet_prod Reg (f := fun x θ => StepModel.angleCut (𝒟.R * 𝒟.t) (ξ θ x))
      fun x hx => hcut hD hS hR (hξ x hx) (hin x hx)
    refine envv_jet_mono (by positivity) ?_ le_rfl h2
    calc (Reg.card : ℝ) * (K * S ^ 8 * D) ≤ (Reg.card + 1) * ((K + C₁ * 256) * S ^ 8 * D) := by
          gcongr
          · linarith
          · linarith
      _ = D' := by rw [hD']; ring
  have h2 := envv_jet_mul hD'0 h1 (envv_jet_mono hD hDD le_rfl hw)
  rw [one_mul] at h2
  refine envv_jet_mono hD'0 le_rfl ?_ (hlet hD'0 (by positivity) (by linarith) h2)
  nlinarith

/-- Where some angle is beyond the cutoff the letter vanishes. -/
theorem envv_letter_zero {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]
    (Reg : Finset (TorusSite (m * 𝒟.L))) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (θ₀ : E)
    (ξ : E → TorusSite (m * 𝒟.L) → Fin M.dim → ℝ) (w : E → ℝ) {D : ℝ} (hD : 0 ≤ D) (hR : 0 < 𝒟.R * 𝒟.t)
    {x : TorusSite (m * 𝒟.L)} (hx : x ∈ Reg) (hc : ContinuousAt (fun θ => ξ θ x) θ₀)
    (hbig : 2 * (𝒟.R * 𝒟.t) ^ 2 < ∑ a, ξ θ₀ x a ^ 2) :
    EnvJet (fun θ => Real.exp (-(𝒟.cutOn m Reg (ξ θ) * w θ)) - 1) θ₀ D 0 := by
  have h1 : ContinuousAt (fun θ => ∑ a, ξ θ x a ^ 2) θ₀ :=
    tendsto_finsetSum _ fun a _ => ((continuousAt_pi.mp hc a).pow 2)
  refine envv_jet_congr (envv_jet_const hD (0 : ℝ) (by rw [norm_zero])) ?_
  filter_upwards [h1.eventually (lt_mem_nhds hbig)] with θ hθ
  have h2 : StepModel.angleCut (𝒟.R * 𝒟.t) (ξ θ x) = 0 := by
    unfold StepModel.angleCut
    refine Real.smoothTransition.zero_of_nonpos ?_
    have h3 : 2 ≤ (∑ a, ξ θ x a ^ 2) / (𝒟.R * 𝒟.t) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; exact hθ.le
    linarith
  have h3 : 𝒟.cutOn m Reg (ξ θ) = 0 := Finset.prod_eq_zero hx h2
  rw [h3, zero_mul, neg_zero, Real.exp_zero, sub_self]

end PCMMassGap
