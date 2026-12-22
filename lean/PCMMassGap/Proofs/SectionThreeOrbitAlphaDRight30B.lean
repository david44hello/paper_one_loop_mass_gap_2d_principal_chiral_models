-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitAlphaDLeft30B
public import PCMMassGap.Proofs.SectionThreeOrbitAlphaC30B
import Mathlib

/-!
# Section 3, the canonical orbit: `α_h`, the partition function in the chart at the identity

`ald_right`: the integral of `exp(-S)` in the chart `q = exp(g (P Y + Z))` is `1 - g² alpMean` up to the order `g³`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory

section Measurable

variable {M : PCMGroupRep} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {L : ℕ} [NeZero L]
  (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (spec : GroupObsSpec M L)

/-- What remains of the action after the exponent of the fluctuation is taken out. -/
noncomputable def aldS {σ : ℝ} (h : ℕ) (l : CanonLists M σ) (n : ℕ) [NeZero n] (Y : TorusSite n → Fin M.dim → ℝ) (g : ℝ)
    (X : TorusSite (n * L) → Fin M.dim → ℝ) : ℝ :=
  (g ^ 2)⁻¹ * alpAction fam spec h n (cfgOf T fun x a => g * Y x a) (cfgOf T fun x a => g * X x a) +
    ∑ x, listsAt T l (g ^ 2)⁻¹ (fun _ => True) (anchoredCfg (cfgOf T fun x a => g * X x a) x) +
    ∑ x, logHaar M T (fun a => g * X x a) - alpGauss fam h n fun x a => X x a - alpPred fam h n Y x a

variable {T fam spec} {Ω : Type} [MeasurableSpace Ω]

/-- The action is a measurable function of the configuration. -/
lemma ald_action_meas (hproj : Measurable fun cfg : (Fin L × Fin L) → M.G => spec.proj (blockMatrixMean M spec cfg))
    (h n : ℕ) [NeZero n] (W : TorusConfig M n) {q : Ω → TorusConfig M (n * L)} (hq : ∀ x, Measurable fun ω => q ω x) :
    Measurable fun ω => alpAction fam spec h n W (q ω) := by
  unfold alpAction alpKin
  have h1 : ∀ x, MMeas fun ω => M.ρ (q ω x) := fun x => mmeas_rho (hq x)
  refine ((Measurable.const_mul ?_ _).add (Measurable.const_mul ?_ _)).sub_const _
  · exact Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ => ((h1 x).frobInner (h1 y)).const_mul _
  · refine Finset.measurable_sum _ fun y _ => Measurable.pow_const ?_ 2
    have h2 : MMeas fun ω => M.ρ (spec.proj (blockMatrixMean M spec (readTorusBlock n L y (q ω)))) :=
      mmeas_rho (hproj.comp (Measurable.of_eval fun p => hq _))
    unfold PCMGroupRep.chordDist frobNormSq
    exact Real.continuous_sqrt.measurable.comp (((MMeas.const _).sub h2).frobInner ((MMeas.const _).sub h2))

lemma ald_lists_meas (hT : IsLieFrame M T) {σ : ℝ} (hσ : 0 ≤ σ) (l : CanonLists M σ) (b : ℝ) (n : ℕ) [NeZero n]
    {q : Ω → TorusConfig M n} (hq : ∀ x, Measurable fun ω => q ω x) :
    Measurable fun ω => ∑ x, listsAt T l b (fun _ => True) (anchoredCfg (q ω) x) :=
  Finset.measurable_sum _ fun _ _ => measurable_listsAt hT (fun _ => hq _) hσ l b

lemma ald_logHaar_meas {n : ℕ} {ξ : Ω → TorusSite n → Fin M.dim → ℝ} (hξ : ∀ x a, Measurable fun ω => ξ ω x a)
    (x : TorusSite n) : Measurable fun ω => logHaar M T (ξ ω x) := by
  unfold logHaar
  exact (Real.measurable_log.comp ((continuous_logHaar_arg M T).measurable.comp (Measurable.of_eval fun a => hξ x a))).neg

lemma ald_cfg_meas (hT : IsLieFrame M T) {n : ℕ} {ξ : Ω → TorusSite n → Fin M.dim → ℝ}
    (hξ : ∀ x a, Measurable fun ω => ξ ω x a) (x : TorusSite n) : Measurable fun ω => cfgOf T (ξ ω) x :=
  (continuous_expG hT).measurable.comp (Measurable.of_eval fun a => hξ x a)

lemma ald_S_meas (hT : IsLieFrame M T) {σ : ℝ} (hσ : 0 ≤ σ)
    (hproj : Measurable fun cfg : (Fin L × Fin L) → M.G => spec.proj (blockMatrixMean M spec cfg)) (h : ℕ)
    (l : CanonLists M σ) (n : ℕ) [NeZero n] (Y : TorusSite n → Fin M.dim → ℝ) (g : ℝ)
    {X : Ω → TorusSite (n * L) → Fin M.dim → ℝ} (hX : ∀ x a, Measurable fun ω => X ω x a) :
    Measurable fun ω => aldS T fam spec h l n Y g (X ω) := by
  have hgX : ∀ x a, Measurable fun ω => g * X ω x a := fun x a => (hX x a).const_mul g
  have hc := ald_cfg_meas hT hgX
  unfold aldS
  refine ((((ald_action_meas hproj h n _ hc).const_mul _).add (ald_lists_meas hT hσ l _ (n * L) hc)).add
    (Finset.measurable_sum _ fun x _ => ald_logHaar_meas hgX x)).sub ?_
  unfold alpGauss
  exact (Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ =>
    (((hX x a).sub_const _).mul ((hX y a).sub_const _)).const_mul _).const_mul _

end Measurable

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ : ℝ}

/-- **The partition function through order two in the chart at the identity.** -/
theorem ald_right (H : TorCtx M T L fam spec τ) (hσ : 0 < σ) (h : ℕ) (l : CanonLists M σ) (n : ℕ) [NeZero n]
    (Y : TorusSite n → Fin M.dim → ℝ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r₁, 0 < r₁ → r₁ ≤ r₀ → ∃ C' g₀ : ℝ, 0 < g₀ ∧ ∀ g, 0 < g → g ≤ g₀ →
      ∀ D : Set (EuclideanSpace ℝ (TorusSite (n * L) × Fin M.dim)), MeasurableSet D →
        (∀ Z, (∀ p, |g * Z p| ≤ r₁ / 4) → Z ∈ D) → (∀ Z ∈ D, ∀ p, |g * Z p| ≤ 4 * r₁) →
        |∫ Z in D, Real.exp (-aldS T fam spec h l n Y g fun x a => alpPred fam h n Y x a + Z (x, a))
            ∂((fullModel T fam spec h l).law n) - (1 - g ^ 2 * alpMean T fam spec h l n Y)| ≤ C' * g ^ 3 := by
  set c := holePrecLowerConst L with hc
  have hc0 : 0 < c := holePrecLowerConst_pos H.six
  obtain ⟨r₀, C, hr₀, hC, htay⟩ := alp_taylor H hσ h l n Y (ε := c / 16) (by positivity)
  set P : TorusSite (n * L) → Fin M.dim → ℝ := alpPred fam h n Y with hP
  set R₀ : ℝ := (∑ x, ∑ a, |P x a|) + ∑ x, ∑ a, |Y x a| with hR₀'
  have hP0 : 0 ≤ ∑ x, ∑ a, |P x a| := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hY0 : 0 ≤ ∑ x, ∑ a, |Y x a| := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hR₀ : 0 ≤ R₀ := add_nonneg hP0 hY0
  have hYb : ∀ x a, |Y x a| ≤ R₀ := fun x a => (ald_bdd Y x a).trans (by linarith)
  have hPb : ∀ x a, |P x a| ≤ R₀ := fun x a => (ald_bdd P x a).trans (by linarith)
  set K : ℝ := ∑ x, ∑ a, P x a ^ 2 with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  set μ := (fullModel T fam spec h l).law n with hμ
  have hμ' : μ = _ := law_full (T := T) (fam := fam) (spec := spec) h l n
  have : IsProbabilityMeasure μ := by rw [hμ']; infer_instance
  let X : EuclideanSpace ℝ (TorusSite (n * L) × Fin M.dim) → TorusSite (n * L) → Fin M.dim → ℝ := fun Z x a => P x a + Z (x, a)
  have hXm : ∀ x a, Measurable fun Z => X Z x a := fun x a => (measurable_coord (x, a)).const_add _
  let N : EuclideanSpace ℝ (TorusSite (n * L) × Fin M.dim) → ℝ := zN (L := L) R₀
  have hN1 : ∀ Z, 1 ≤ N Z := fun Z => one_le_zN hR₀ Z
  have hsum1 : ∀ Z, 1 + ∑ x, ∑ a, |X Z x a| ≤ N Z := fun Z => by
    have h1 : ∑ x, ∑ a, |X Z x a| ≤ ∑ x, ∑ a, |P x a| + ∑ x, ∑ a, |Z (x, a)| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun a _ => abs_add_le _ _
    change _ ≤ R₀ + 1 + ∑ p, |Z p|
    rw [sum_sites]
    linarith
  have hsum0 : ∀ Z, 0 ≤ ∑ x, ∑ a, |X Z x a| := fun Z => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsum2 : ∀ Z, ∑ x, ∑ a, X Z x a ^ 2 ≤ 2 * ∑ p, Z p ^ 2 + 2 * K := fun Z => by
    rw [sum_sites, hK, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    change (P x a + Z (x, a)) ^ 2 ≤ _
    nlinarith [sq_nonneg (P x a - Z (x, a))]
  let b : EuclideanSpace ℝ (TorusSite (n * L) × Fin M.dim) → ℝ := fun Z => alpAct T fam h l n Y (X Z)
  -- the expansion at one fluctuation and small coupling
  have htay' : ∀ g, 0 < g → g ≤ 1 → g * R₀ ≤ r₀ → ∀ Z, (∀ x a, |g * X Z x a| ≤ r₀) →
      |aldS T fam spec h l n Y g (X Z)| ≤ c / 16 * ∑ x, ∑ a, X Z x a ^ 2 + C ∧
        |aldS T fam spec h l n Y g (X Z) - g ^ 2 * b Z| ≤ C * (g ^ 3 * N Z ^ 6) := fun g hg hg1 hgR Z hZ => by
    obtain ⟨h1, h2⟩ := htay g hg hg1 (fun x a => by
      rw [abs_mul, abs_of_pos hg]; exact (mul_le_mul_of_nonneg_left (hYb x a) hg.le).trans hgR) (X Z) hZ
    refine ⟨h1, h2.trans ?_⟩
    have h3 : (1 + ∑ x, ∑ a, |X Z x a|) ^ 6 ≤ N Z ^ 6 := pow_le_pow_left₀ (by linarith [hsum0 Z]) (hsum1 Z) 6
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) hC
  -- a coupling that is small enough for a given fluctuation
  set g₁ : ℝ := min 1 r₀ with hg₁
  have hg₁0 : 0 < g₁ := lt_min one_pos hr₀
  have hsmall : ∀ Z g, 0 < g → g ≤ g₁ / N Z → g ≤ 1 ∧ g * R₀ ≤ r₀ ∧ ∀ x a, |g * X Z x a| ≤ r₀ := fun Z g hg hgg => by
    have hNp : 0 < N Z := by linarith [hN1 Z]
    have h1 : g * N Z ≤ g₁ := by rwa [le_div_iff₀ hNp] at hgg
    have h2 : g ≤ g * N Z := le_mul_of_one_le_right hg.le (hN1 Z)
    have hRN : R₀ ≤ N Z := by
      change R₀ ≤ R₀ + 1 + ∑ p, |Z p|
      have := Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) => abs_nonneg (Z p); linarith
    refine ⟨h2.trans (h1.trans (min_le_left _ _)), ?_, fun x a => ?_⟩
    · exact (mul_le_mul_of_nonneg_left hRN hg.le).trans (h1.trans (min_le_right _ _))
    · rw [abs_mul, abs_of_pos hg]
      refine (mul_le_mul_of_nonneg_left ?_ hg.le).trans (h1.trans (min_le_right _ _))
      exact (ald_bdd (X Z) x a).trans (by linarith [hsum1 Z])
  -- the second order is bounded by a power of the size
  set C₁ : ℝ := (c / 16 + 2 * C) / g₁ ^ 2 with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hb : ∀ Z, |b Z| ≤ C₁ * N Z ^ 6 := fun Z => by
    have hNp : 0 < N Z := by linarith [hN1 Z]
    have hg : 0 < g₁ / N Z := div_pos hg₁0 hNp
    obtain ⟨h1, h2, h3⟩ := hsmall Z _ hg le_rfl
    obtain ⟨h4, h5⟩ := htay' _ hg h1 h2 Z h3
    set g := g₁ / N Z with hgdef
    have hgN : g * N Z = g₁ := div_mul_cancel₀ _ hNp.ne'
    have h6 : ∑ x, ∑ a, X Z x a ^ 2 ≤ N Z ^ 2 := by
      have e1 : ∑ x, ∑ a, X Z x a ^ 2 ≤ (∑ x, ∑ a, |X Z x a|) ^ 2 := by
        rw [sq (∑ x, ∑ a, |X Z x a|), Finset.sum_mul]
        refine Finset.sum_le_sum fun x _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [← sq_abs, sq]
        exact mul_le_mul_of_nonneg_left (ald_bdd (X Z) x a) (abs_nonneg _)
      exact e1.trans (pow_le_pow_left₀ (hsum0 Z) (by linarith [hsum1 Z]) 2)
    have hN2 : N Z ^ 2 ≤ N Z ^ 4 := pow_le_pow_right₀ (hN1 Z) (by norm_num)
    have hN3 : N Z ^ 3 ≤ N Z ^ 4 := pow_le_pow_right₀ (hN1 Z) (by norm_num)
    have hN4 : 1 ≤ N Z ^ 4 := one_le_pow₀ (hN1 Z)
    have h7 : g ^ 3 * N Z ^ 6 ≤ N Z ^ 4 := by
      have e1 : g ^ 3 * N Z ^ 6 = (g * N Z) ^ 3 * N Z ^ 3 := by ring
      rw [e1, hgN]
      exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hg₁0.le (min_le_left _ _))).trans hN3
    have h8 : g ^ 2 * |b Z| ≤ (c / 16 + 2 * C) * N Z ^ 4 := by
      have e1 : g ^ 2 * |b Z| = |g ^ 2 * b Z| := by rw [abs_mul, abs_of_nonneg (sq_nonneg g)]
      have e2 : g ^ 2 * b Z = aldS T fam spec h l n Y g (X Z) - (aldS T fam spec h l n Y g (X Z) - g ^ 2 * b Z) := by ring
      rw [e1, e2]
      refine (abs_sub _ _).trans ((add_le_add h4 h5).trans ?_)
      have e3 : c / 16 * ∑ x, ∑ a, X Z x a ^ 2 ≤ c / 16 * N Z ^ 4 := mul_le_mul_of_nonneg_left (h6.trans hN2) (by positivity)
      have e4 : C * (g ^ 3 * N Z ^ 6) ≤ C * N Z ^ 4 := mul_le_mul_of_nonneg_left h7 hC
      have e5 : C ≤ C * N Z ^ 4 := le_mul_of_one_le_right hC hN4
      linarith
    have h9 : g₁ ^ 2 * |b Z| ≤ (c / 16 + 2 * C) * N Z ^ 6 := by
      calc g₁ ^ 2 * |b Z| = N Z ^ 2 * (g ^ 2 * |b Z|) := by rw [← hgN]; ring
        _ ≤ N Z ^ 2 * ((c / 16 + 2 * C) * N Z ^ 4) := mul_le_mul_of_nonneg_left h8 (by positivity)
        _ = _ := by ring
    rw [hC₁, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  -- it is a limit of measurable functions
  have hbm : Measurable b := by
    let gs : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    have hgs0 : ∀ k, 0 < gs k := fun k => by positivity
    have hgs : Filter.Tendsto gs Filter.atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    refine measurable_of_tendsto_metrizable (f := fun k Z => (gs k ^ 2)⁻¹ * aldS T fam spec h l n Y (gs k) (X Z))
      (fun k => (ald_S_meas H.frame hσ.le H.proj h l n Y (gs k) hXm).const_mul _) ?_
    refine tendsto_pi_nhds.mpr fun Z => ?_
    have hNp : 0 < N Z := by linarith [hN1 Z]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Filter.Tendsto (fun k => C * (gs k * N Z ^ 6)) Filter.atTop (𝓝 0) := by
      have := (hgs.mul_const (N Z ^ 6)).const_mul C
      simpa using this
    refine squeeze_zero' (Filter.Eventually.of_forall fun k => norm_nonneg _) ?_ hlim
    filter_upwards [hgs.eventually (gt_mem_nhds (div_pos hg₁0 hNp))] with k hk
    obtain ⟨h1, h2, h3⟩ := hsmall Z _ (hgs0 k) hk.le
    have h5 := (htay' _ (hgs0 k) h1 h2 Z h3).2
    have hg2 : 0 < gs k ^ 2 := pow_pos (hgs0 k) 2
    have e1 : (gs k ^ 2)⁻¹ * aldS T fam spec h l n Y (gs k) (X Z) - b Z =
        (gs k ^ 2)⁻¹ * (aldS T fam spec h l n Y (gs k) (X Z) - gs k ^ 2 * b Z) := by
      rw [mul_sub, inv_mul_cancel_left₀ hg2.ne']
    rw [e1, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hg2), inv_mul_le_iff₀ hg2]
    calc _ ≤ _ := h5
      _ = _ := by ring
  refine ⟨r₀ / 8, by positivity, fun r₁ hr₁ hr₁0 => ?_⟩
  set C₂ : ℝ := C + C₁ + c / 8 * K with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  have hCC₂ : C ≤ C₂ := by have : 0 ≤ c / 8 * K := by positivity
                           rw [hC₂]; linarith
  have hC₁C₂ : C₁ ≤ C₂ := by have : 0 ≤ c / 8 * K := by positivity
                             rw [hC₂]; linarith
  have hN6 : ∀ Z, 0 ≤ N Z ^ 6 := fun Z => pow_nonneg (zero_le_one.trans (hN1 Z)) 6
  obtain ⟨C', -, hmain⟩ := ald_second (μ := μ) (N := N) (q := fun Z => c / 8 * ∑ p, Z p ^ 2) (a := fun _ => 0) (b := b)
    (k := 6) (C := C₂) (R := 1 / (r₁ / 4)) hN1
    (fun Z => mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => sq_nonneg _))
    (fun k => ald_int H h l n hR₀ k) (measurable_zN R₀).aestronglyMeasurable hC₂0 (by positivity)
    aestronglyMeasurable_const hbm.aestronglyMeasurable
    (fun Z => by rw [abs_zero]; exact mul_nonneg hC₂0 (hN6 Z))
    (fun Z => (hb Z).trans (mul_le_mul_of_nonneg_right hC₁C₂ (hN6 Z)))
  refine ⟨C', min 1 (r₀ / (2 * (R₀ + 1))), lt_min one_pos (by positivity), fun g hg hgg D hD hin hout => ?_⟩
  have hg1 : g ≤ 1 := hgg.trans (min_le_left _ _)
  have hgR : g * R₀ ≤ r₀ / 2 := by
    have h1 := hgg.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hXs : ∀ Z ∈ D, ∀ x a, |g * X Z x a| ≤ r₀ := fun Z hZ x a => by
    have h1 := hout Z hZ (x, a)
    have h2 : |g * P x a| ≤ r₀ / 2 := by
      rw [abs_mul, abs_of_pos hg]; exact (mul_le_mul_of_nonneg_left (hPb x a) hg.le).trans hgR
    change |g * (P x a + Z (x, a))| ≤ r₀
    rw [mul_add]
    exact (abs_add_le _ _).trans (by linarith)
  have h1 := hmain g hg hg1 D (fun Z => aldS T fam spec h l n Y g (X Z)) hD
    (ald_S_meas H.frame hσ.le H.proj h l n Y g hXm).aestronglyMeasurable
    (fun Z hZ => ald_far hR₀ hg (by positivity) fun h => hZ (hin Z h))
    (fun Z hZ => by
      have h2 := (htay' g hg hg1 (by linarith) Z (hXs Z hZ)).2
      rw [mul_zero, zero_add]
      exact h2.trans (mul_le_mul_of_nonneg_right hCC₂ (mul_nonneg (by positivity) (hN6 Z))))
    (fun Z hZ => by
      have h2 := (htay' g hg hg1 (by linarith) Z (hXs Z hZ)).1
      have h3 := mul_le_mul_of_nonneg_left (hsum2 Z) (show 0 ≤ c / 16 by positivity)
      rw [hC₂]
      linarith)
  have e : 1 - g * ∫ _Z : EuclideanSpace ℝ (TorusSite (n * L) × Fin M.dim), (0 : ℝ) ∂μ +
      g ^ 2 * ((∫ _Z : EuclideanSpace ℝ (TorusSite (n * L) × Fin M.dim), (0 : ℝ) ^ 2 ∂μ) / 2 - ∫ Z, b Z ∂μ) =
        1 - g ^ 2 * alpMean T fam spec h l n Y := by
    have : ∫ Z, b Z ∂μ = alpMean T fam spec h l n Y := rfl
    rw [this]; simp; ring
  rw [e] at h1
  exact h1

end PCMMassGap
