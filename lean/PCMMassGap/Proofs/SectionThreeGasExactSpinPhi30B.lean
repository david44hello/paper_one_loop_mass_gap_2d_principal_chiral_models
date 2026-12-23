-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactSpinAtom30B
public import PCMMassGap.Proofs.InversionSymmetry
import Mathlib

/-!
# Section 3, the gas of one step: the integral of a family under multiplication of all output spins

The Haar measure is invariant under left and right multiplication, and the law of the field under the adjoint action.
So `phi` does not change, if all output spins are multiplied by fixed elements (`exa_phi_two`). In the regime the
cutoff `R t` is far below the radius of the tube (`exa_regime_spin`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical Extract Filter

/-! ### 1. The measure -/

section Measure

variable {M : PCMGroupRep}

lemma exa_haar_two (g h : M.G) {ι : Type*} [Fintype ι] :
    (M.productHaar ι).map (exa_two g h) = M.productHaar ι := by
  have : M.haarProb.IsMulRightInvariant := haarProb_isMulRightInvariant M
  have h1 : MeasurePreserving (fun x : M.G => g * x * h) M.haarProb M.haarProb :=
    (measurePreserving_mul_right M.haarProb h).comp (measurePreserving_mul_left M.haarProb g)
  have h2 := measurePreserving_pi (fun _ : ι => M.haarProb) (fun _ : ι => M.haarProb) (f := fun _ x => g * x * h)
    fun _ => h1
  exact h2.map_eq

lemma exa_two_meas (g h : M.G) {ι : Type*} : Measurable (exa_two (S := ι) g h) := by
  unfold exa_two
  refine measurable_pi_iff.2 fun x => ?_
  have h1 : Measurable fun V : ι → M.G => V x := measurable_pi_apply x
  exact (h1.const_mul g).mul_const h

omit M in
/-- Change of variables by a map that preserves the measure. -/
lemma exa_int_map {A : Type*} [MeasurableSpace A] {μ : Measure A} {Φ : A → A} (hμ : μ.map Φ = μ) (hΦ : Measurable Φ)
    {G G' : A → ℝ} (hG : Measurable G) (h : ∀ ω, G (Φ ω) = G' ω) : ∫ ω, G ω ∂μ = ∫ ω, G' ω ∂μ := by
  have h5 := integral_map (μ := μ) hΦ.aemeasurable hG.aestronglyMeasurable
  rw [hμ] at h5
  rw [h5]
  exact integral_congr_ae (Eventually.of_forall h)

variable {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

lemma exa_nu_two (hT : IsLieFrame M 𝒟.T) (g h : M.G) {P : Finset (Seed m 𝒟.L)} (hP : (𝒟.winCov m P).PosSemidef) :
    (exa_nu 𝒟 m P).map (Prod.map (exa_two g h) (exa_rot 𝒟.T g)) = exa_nu 𝒟 m P := by
  have h1 := Measure.map_prod_map (M.productHaar (TorusSite (m * 𝒟.L))) (𝒟.law m P)
    (exa_two_meas g h (ι := TorusSite (m * 𝒟.L))) (exa_rot_meas (T := 𝒟.T) (S := TorusSite (m * 𝒟.L)) g)
  have h2 : (𝒟.law m P).map (exa_rot 𝒟.T g) = 𝒟.law m P :=
    exa_gauss_ad hT g (𝒟.winCov m P) (exa_colCov_psd 𝒟 m hP)
  unfold exa_nu
  exact h1.symm.trans (congrArg₂ Measure.prod (exa_haar_two g h) h2)

/-- The integrand of a family at the multiplied spins. -/
lemma exa_G_two (hD : exa_Reg 𝒟) (hs : exa_Spin 𝒟) (hold : exa_OldSpin 𝒟) (τ : ℝ) {P : Finset (Seed m 𝒟.L)}
    {Γ : Finset (Atom m 𝒟.L)} (hf : ∀ α ∈ Γ, 𝒟.Free m P α) (hb : ∀ α ∈ Γ, exa_Bulk 𝒟 m α)
    (cb : Finset (TorusBond (m * 𝒟.L))) (g h : M.G) (V : TorusConfig M m) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L)
    (u : TorusConfig M (m * 𝒟.L)) (Z : GasData.Field M m 𝒟.L) :
    exa_G 𝒟 m τ P P Γ cb (exa_two g h V) tag (exa_two g h u, exa_rot 𝒟.T g Z) = exa_G 𝒟 m τ P P Γ cb V tag (u, Z) := by
  unfold exa_G
  have h2 := exa_core_two g h hs P V u Z hD.inv.lists τ P cb tag
  have h3 : ∀ α ∈ Γ, 𝒟.atomVal m τ P (exa_two g h V) (exa_two g h u) tag (exa_rot 𝒟.T g Z) α =
      𝒟.atomVal m τ P V u tag Z α := fun α hα =>
    exa_atomVal_two g h hD.sc hs hD.inv.lists hold V u Z tag τ α (hf α hα) (hb α hα)
  exact congrArg₂ (· * ·) h2 (Finset.prod_congr rfl h3)

lemma exa_int_two (hT : IsLieFrame M 𝒟.T) (g h : M.G) {P : Finset (Seed m 𝒟.L)} (hP : (𝒟.winCov m P).PosSemidef)
    {G G' : TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L → ℝ} (hG : Measurable G)
    (hGG : ∀ u Z, G (exa_two g h u, exa_rot 𝒟.T g Z) = G' (u, Z)) :
    ∫ ω, G ω ∂(exa_nu 𝒟 m P) = ∫ ω, G' ω ∂(exa_nu 𝒟 m P) := by
  have h1 := exa_nu_two hT g h hP
  have h2 : Measurable (exa_two g h : TorusConfig M (m * 𝒟.L) → TorusConfig M (m * 𝒟.L)) := exa_two_meas g h
  have h3 : Measurable (exa_rot 𝒟.T g : GasData.Field M m 𝒟.L → GasData.Field M m 𝒟.L) := exa_rot_meas g
  have h4 := h2.prodMap h3
  generalize exa_nu 𝒟 m P = μ at h1 ⊢
  exact exa_int_map h1 h4 hG fun ω => hGG ω.1 ω.2

/-- **Left and right multiplication of the output spins.** -/
theorem exa_phi_two (hD : exa_Reg 𝒟) (hm : 𝒟.Period m) (hs : exa_Spin 𝒟) (hold : exa_OldSpin 𝒟) (τ : ℝ)
    {Γ : Finset (Atom m 𝒟.L)} (hb : ∀ α ∈ Γ, exa_Bulk 𝒟 m α) (g h : M.G) (V : TorusConfig M m) :
    𝒟.phi m τ Γ (fun x => g * V x * h) = 𝒟.phi m τ Γ V := by
  have h0 := exa_phi_eq 𝒟 m hD.sc τ Γ (exa_two g h V)
  have h1 := exa_phi_eq 𝒟 m hD.sc τ Γ V
  by_cases hadm : 𝒟.Adm m Γ
  · rw [ite_eq_left hadm] at h0 h1
    refine h0.trans (Eq.trans (Finset.sum_congr rfl fun tag _ => ?_) h1.symm)
    have h2 := exa_G_meas' hD hm τ (patOf Γ) (patOf Γ) Γ (covBonds Γ) (exa_two g h V) tag
    have h3 := exa_G_two hD hs hold τ hadm.1 hb (covBonds Γ) g h V tag
    have h4 := exa_int_two hD.frame g h (hD.psd m (patOf Γ)) h2 h3
    exact congrArg (fun r => (∏ Y, 𝒟.spec.b_wt (tag Y)) * r) h4
  · rw [ite_eq_right hadm] at h0 h1
    exact h0.trans h1.symm

end Measure

/-! ### 2. The regime -/

lemma exa_frob_cont {N : ℕ} : Continuous fun A : Matrix (Fin N) (Fin N) ℂ => frobNormSq A := by
  unfold frobNormSq frobInner
  exact Complex.continuous_re.comp (Continuous.matrix_trace (continuous_id.matrix_conjTranspose.matrix_mul continuous_id))

/-- Small angles give matrices close to the identity. -/
lemma exa_small_exp {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (ch : LieChart M T)
    {δ : ℝ} (hδ : 0 < δ) : ∃ r : ℝ, 0 < r ∧ ∀ y : Fin M.dim → ℝ, ∑ a, y a ^ 2 ≤ r ^ 2 →
      frobNormSq (M.ρ (expG M T y) - 1) ≤ δ ^ 2 / 2 := by
  have hc : Continuous fun y : Fin M.dim → ℝ => frobNormSq (M.ρ (expG M T y) - 1) :=
    exa_frob_cont.comp ((M.ρ_continuous.comp ch.exp_cont).sub continuous_const)
  have h0 : frobNormSq (M.ρ (expG M T 0) - 1) < δ ^ 2 / 2 := by
    rw [expG_zero, map_one, sub_self]
    have : frobNormSq (0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) = 0 := by simp [frobNormSq, frobInner]
    rw [this]; positivity
  obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff_ball.mp (hc.continuousAt.eventually (gt_mem_nhds h0))
  refine ⟨r / 2, half_pos hr, fun y hy => (h1 y ?_).le⟩
  rw [mem_ball_zero_iff, pi_norm_lt_iff hr]
  intro a
  rw [Real.norm_eq_abs]
  refine abs_lt_of_sq_lt_sq ?_ hr.le
  have h2 : y a ^ 2 ≤ ∑ b, y b ^ 2 := Finset.single_le_sum (f := fun b => y b ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ a)
  nlinarith

/-- The cutoff is far below the radius of the tube. -/
lemma exa_regime_tube (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ch : LieChart M T) (K : O4Consts) (d0 σ : ℝ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ y : Fin M.dim → ℝ, ∑ a, y a ^ 2 ≤ 2 * (𝒟.R * 𝒟.t) ^ 2 →
      frobNormSq (M.ρ (expG M 𝒟.T y) - 1) ≤ 𝒟.spec.δ ^ 2 / 2 := by
  refine ⟨1, 0, one_pos, fun W D _ _ δ hδ hδ_le => ⟨16, le_rfl, fun L hL neL _ _ fam _ _ B =>
    ⟨0, 0, fun Cadm P _ hP => ?_⟩⟩⟩
  obtain ⟨r, hr, h1⟩ := exa_small_exp ch hδ
  have hγ := gas_blockGamma_nonneg M L
  have hlog : Tendsto (fun H' : ℝ => Real.log (H' + blockGamma M L)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have hev := (hlog.eventually (eventually_rad_pow P (2 / r) (by positivity) 1)).and (eventually_gt_atTop 1)
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.1 hev
  refine ⟨H₀, fun H' hH' h lists _ _ b _ _ S _ N _ y hy => h1 y (hy.trans ?_)⟩
  obtain ⟨e1, e2⟩ := hH₀ H' hH'
  have hH0 : 0 < H' + blockGamma M L := by linarith
  have ht : terminalCutoff P (H' + blockGamma M L) = cutX P (Real.log (H' + blockGamma M L)) := terminalCutoff_eq hH0
  have hx : 0 < Real.log (H' + blockGamma M L) := Real.log_pos (by linarith)
  have ht0 : 0 < cutX P (Real.log (H' + blockGamma M L)) := cutX_pos hx
  change 2 * ((radX (Real.log (H' + blockGamma M L)) : ℝ) * terminalCutoff P (H' + blockGamma M L)) ^ 2 ≤ r ^ 2
  rw [ht]
  rw [pow_one, div_mul_eq_mul_div, div_le_one hr] at e1
  have h2 : 0 ≤ (radX (Real.log (H' + blockGamma M L)) : ℝ) * cutX P (Real.log (H' + blockGamma M L)) :=
    mul_nonneg (Nat.cast_nonneg _) ht0.le
  nlinarith

/-- **The regime of the left and right multiplications.** -/
theorem exa_regime_spin (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) (d0 σ : ℝ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => exa_Reg 𝒟 ∧ exa_Spin 𝒟 ∧ exa_OldSpin 𝒟 := by
  refine ((exa_regime M hM T hT ch K d0 σ).and (exa_regime_tube M hM T ch K d0 σ)).mono ?_
  rintro 𝒟 ⟨hD, htube⟩
  have hR : (0 : ℝ) < 𝒟.R := by
    have h1 := hD.sc.R_ge
    have h2 := hD.sc.L_ge
    exact_mod_cast (by omega : 0 < 𝒟.R)
  exact ⟨hD, ⟨hD.frame, mul_pos hR hD.sc.t_pos, hD.chart, htube⟩,
    ⟨hD.cls.err_reg.bulk_spin, hD.cls.cov_reg.bulk_spin⟩⟩

end PCMMassGap
