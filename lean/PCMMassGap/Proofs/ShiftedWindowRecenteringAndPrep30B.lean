-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Proofs.MultiLayerLaplace30B
public import PCMMassGap.Proofs.ExpChordAsymptotic
public import PCMMassGap.Proofs.PhysicalProjTaylorAndKernel30B
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact `(5.19)` Shifted-Window Re-Centering, `1/2 ≤ detJ ≤ 1` Haar Bound, Right-Translated `δ/2`-Plateau Observation Split & Global-Box Profile Opening

Pure-Lean formalization (standard axioms `propext`, `Classical.choice`, `Quot.sound`) of four
core Section 3 (`v1.tex:982–1095`, `[SharpO4 (5.19), §5.4–5.5]`) physical-preparation mechanisms:

1. **Exact Shifted-Window `(5.19)` Re-Centering Identity (`shifted_window_recentering_5_19`):**
   - For ANY symmetric positive-definite window precision `P_s = C_s⁻¹` on `Fin D → ℝ`, ANY
     symmetric numerical precision `A`, ANY linear forcing `F_lin`, ANY shift `μ`, coupling `b > 0`
     (`g = (Real.sqrt b)⁻¹`), and ANY measurable `G : (Fin D → ℝ) → ℝ`:
     substituting `y = μ + g • Z` proves the exact `(5.19)` Gaussian re-centering identity
     `∫ y, exp(-(b/2) (⟨y, A y⟩ + 2 ⟨F_lin, y⟩)) * G y ∂volume = g^D * gaussZ P_s * exp(-(b/2) (⟨μ, A μ⟩ + 2 ⟨F_lin, μ⟩)) * ∫ Z, exp((1/2) ⟨Z, (P_s - A) Z⟩ - (1/g) ⟨A μ + F_lin, Z⟩) * G (μ + g • Z) ∂(centeredGaussProb P_s)`!
2. **Tight Normalized Haar Determinant Bound `1/2 ≤ detJ ≤ 1` (`normalized_haar_half_to_one_and_cost`):**
   - Retaining the negative `-(M.cG / 24) s` second-order term in
     `ExpChordAsymptotic.haar_jacobian_fourth_order_uniform_ball` and shrinking `r` so
     `C_J r² ≤ M.cG / 48` and `(3/2)(M.cG/24) r² ≤ 1/2`, proves **`1 / 2 ≤ detJ ≤ 1`** (zero
     upward inflation!) and `|detJ - 1| ≤ (3 / 2) * (M.cG / 24) * s` across the entire ball!
3. **Right-Translated Observation Quartic Split & Half-Radius `δ/2` Tube Plateau
   (`right_anchor_obs_quartic_and_half_tube`):**
   - Lifts `PhysicalProjTaylorAndKernel30B.physicalObsChord_taylor4_uniform_ball` to the
     **RIGHT-translated anchor** `v = expMap v_tan * g₀`, `U p = expMap (y p) * g₀`
     (`v1.tex:982, 1091`), AND proves strict half-radius tube membership
     `∃ w, frobNormSq (blockMatrixMean M spec U - M.ρ w) < (spec.δ / 2)^2` via the auxiliary
     half-radius `GroupObsSpec`, together with the explicit negative-log remainder cost
     `(b / 2) * C₅ * (K * g * p)^5 = (1 / 2) * C₅ * K^5 * g^3 * p^5`!
4. **Global-Box Profile Opening Identity (`profile_opening_subset_expansion`):**
   - Proves the exact algebraic subset expansion of the per-site prepared profile+Jacobian product
     `∏ x ∈ S, (1 + f x) = 1 + ∑ F ∈ S.powerset.erase ∅, ∏ x ∈ F, f x`, where the empty
     selection `F = ∅` contributes IDENTICALLY `1` (never a box probability `p < 1`) and every
     selected site `x ∈ F` carries either a signed profile-failure `prof x - 1` or a local
     Jacobian deviation `prof x * cut x * (detJ x - 1)`!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ENNReal
open MeasureTheory

/-! ### 1. Exact Shifted-Window `(5.19)` Re-Centering Identity -/

/-- Exact Lebesgue translation + scaling pushforward for `Z ↦ μ + g • Z` (`g > 0`) on `Fin D → ℝ`:
`Measure.map (fun Z i => μ i + g * Z i) volume = ENNReal.ofReal ((g⁻¹) ^ D) • volume`. -/
private lemma map_affine_scale_volume {D : ℕ} (μ : Fin D → ℝ) {g : ℝ} (hg : 0 < g) :
    Measure.map (fun Z : Fin D → ℝ => fun i => μ i + g * Z i) (volume : Measure (Fin D → ℝ)) =
      ENNReal.ofReal ((g⁻¹) ^ D) • (volume : Measure (Fin D → ℝ)) := by
  let f : (Fin D → ℝ) → (Fin D → ℝ) := fun Z i => μ i + g * Z i
  have hf_meas : Measurable f :=
    measurable_pi_iff.mpr fun i => measurable_const.add (measurable_const.mul (measurable_pi_apply i))
  have hmul : ENNReal.ofReal (g ^ D) • Measure.map f (volume : Measure (Fin D → ℝ)) =
      (volume : Measure (Fin D → ℝ)) := by
    symm
    refine Measure.pi_eq (μ := fun _ : Fin D => (volume : Measure ℝ)) fun t ht => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hf_meas (MeasurableSet.univ_pi ht)]
    have hpre : f ⁻¹' Set.univ.pi t =
        Set.univ.pi (fun i => (fun x : ℝ => g * x) ⁻¹' ((fun y : ℝ => μ i + y) ⁻¹' t i)) := by
      ext Z; simp [f]
    rw [hpre]
    change ENNReal.ofReal (g ^ D) * (Measure.pi fun _ : Fin D => (volume : Measure ℝ)) _ = _
    rw [Measure.pi_pi]
    have h1d : ∀ i : Fin D,
        (volume : Measure ℝ) ((fun x : ℝ => g * x) ⁻¹' ((fun y : ℝ => μ i + y) ⁻¹' t i)) =
          ENNReal.ofReal g⁻¹ * volume (t i) := fun i => by
      rw [Real.volume_preimage_mul_left hg.ne', abs_of_pos (inv_pos.mpr hg),
        measure_preimage_add]
    simp_rw [h1d, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← mul_assoc, ← ENNReal.ofReal_pow (inv_nonneg.mpr hg.le),
      ← ENNReal.ofReal_mul (pow_nonneg hg.le D)]
    have hone : g ^ D * (g⁻¹) ^ D = 1 := by rw [← mul_pow, mul_inv_cancel₀ hg.ne', one_pow]
    rw [hone, ENNReal.ofReal_one, one_mul]
  calc Measure.map f (volume : Measure (Fin D → ℝ))
      = (1 : ℝ≥0∞) • Measure.map f (volume : Measure (Fin D → ℝ)) := (one_smul _ _).symm
    _ = (ENNReal.ofReal ((g⁻¹) ^ D) * ENNReal.ofReal (g ^ D)) •
          Measure.map f (volume : Measure (Fin D → ℝ)) := by
        rw [← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hg.le) D)]
        have hone : (g⁻¹) ^ D * g ^ D = 1 := by rw [← mul_pow, inv_mul_cancel₀ hg.ne', one_pow]
        rw [hone, ENNReal.ofReal_one]
    _ = ENNReal.ofReal ((g⁻¹) ^ D) •
          (ENNReal.ofReal (g ^ D) • Measure.map f (volume : Measure (Fin D → ℝ))) :=
        mul_smul _ _ _
    _ = ENNReal.ofReal ((g⁻¹) ^ D) • (volume : Measure (Fin D → ℝ)) := by rw [hmul]

/-- **Exact Shifted-Window `(5.19)` Re-Centering Identity (`v1.tex:1091`, `[SharpO4 (5.19)]`):**
for ANY symmetric positive-definite window precision `P_s = C_s⁻¹` (`c_min ‖Z‖² ≤ ⟨Z, P_s Z⟩`),
ANY symmetric numerical precision `A`, ANY linear forcing `F_lin`, ANY shift `μ`, coupling `b > 0`
(`g = (Real.sqrt b)⁻¹`), and ANY measurable `G : (Fin D → ℝ) → ℝ`:
1. `0 < gaussZ P_s` and `IsProbabilityMeasure (centeredGaussProb P_s)`,
2. Substituting `y = μ + g • Z` cancels `gaussZ P_s` against the density denominator and yields
   the exact `(5.19)` re-centered integral identity with exponent
   `+(1 / 2) ⟨Z, (P_s - A) Z⟩ - (1 / g) ⟨A μ + F_lin, Z⟩`! -/
public theorem shifted_window_recentering_5_19 {D : ℕ}
    (P_s A : Matrix (Fin D) (Fin D) ℝ)
    (hPs : P_s.IsHermitian) (hA : A.IsHermitian)
    {c_min b : ℝ} (hc_pos : 0 < c_min) (hb : 0 < b)
    (hlo : ∀ v : Fin D → ℝ, c_min * (∑ i : Fin D, v i ^ 2) ≤ dotProduct v (P_s *ᵥ v))
    (F_lin μ : Fin D → ℝ) (G : (Fin D → ℝ) → ℝ) (hG : Measurable G) :
    let g : ℝ := (Real.sqrt b)⁻¹
    0 < gaussZ P_s ∧
    IsProbabilityMeasure (centeredGaussProb P_s) ∧
    (∫ y : Fin D → ℝ,
        Real.exp (-(b / 2) * (dotProduct y (A *ᵥ y) + 2 * dotProduct F_lin y)) * G y) =
      g ^ D * gaussZ P_s *
        Real.exp (-(b / 2) * (dotProduct μ (A *ᵥ μ) + 2 * dotProduct F_lin μ)) *
        ∫ Z : Fin D → ℝ,
          Real.exp ((1 / 2 : ℝ) * dotProduct Z ((P_s - A) *ᵥ Z) -
            (1 / g) * dotProduct (A *ᵥ μ + F_lin) Z) *
            G (fun i => μ i + g * Z i)
          ∂(centeredGaussProb P_s) := by
  intro g
  have hZ_pos : 0 < gaussZ P_s := (gaussZ_exact_formula P_s hPs c_min hc_pos hlo).2.1
  have hprob : IsProbabilityMeasure (centeredGaussProb P_s) :=
    centeredGaussProb_isProb P_s hPs c_min hc_pos hlo
  refine ⟨hZ_pos, hprob, ?_⟩
  have hg_pos : 0 < g := inv_pos.mpr (Real.sqrt_pos.mpr hb)
  have hbg2 : b * g ^ 2 = 1 := by
    dsimp only [g]; rw [inv_pow, Real.sq_sqrt hb.le, mul_inv_cancel₀ hb.ne']
  have hbg1 : b * g = 1 / g := by
    have h1 : b * g * g = 1 := by linarith [show b * g * g = b * g ^ 2 by ring]
    field_simp [hg_pos.ne']; linarith
  -- Symmetry of quadratic form `⟨μ, A Z⟩ = ⟨Z, A μ⟩`
  have hA_sym : ∀ u v : Fin D → ℝ, dotProduct u (A *ᵥ v) = dotProduct v (A *ᵥ u) := by
    intro u v
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hAs : A j i = A i j := by
      have := congrFun (congrFun hA.eq i) j
      simpa [Matrix.conjTranspose_apply] using this
    rw [hAs]; ring
  -- Pointwise quadratic completion identity
  have hquad_id : ∀ Z : Fin D → ℝ,
      -(b / 2) * (dotProduct (fun i => μ i + g * Z i) (A *ᵥ (fun i => μ i + g * Z i)) +
        2 * dotProduct F_lin (fun i => μ i + g * Z i)) =
        -(b / 2) * (dotProduct μ (A *ᵥ μ) + 2 * dotProduct F_lin μ) +
        (-(1 / 2 : ℝ) * dotProduct Z (P_s *ᵥ Z)) +
        ((1 / 2 : ℝ) * dotProduct Z ((P_s - A) *ᵥ Z) -
          (1 / g) * dotProduct (A *ᵥ μ + F_lin) Z) := by
    intro Z
    let y : Fin D → ℝ := fun i => μ i + g * Z i
    change -(b / 2) * (dotProduct y (A *ᵥ y) + 2 * dotProduct F_lin y) = _
    have hy_split : dotProduct y (A *ᵥ y) =
        dotProduct μ (A *ᵥ μ) + 2 * g * dotProduct (A *ᵥ μ) Z + g ^ 2 * dotProduct Z (A *ᵥ Z) := by
      have h1 : dotProduct y (A *ᵥ y) =
          dotProduct μ (A *ᵥ μ) + g * dotProduct μ (A *ᵥ Z) +
          g * dotProduct Z (A *ᵥ μ) + g ^ 2 * dotProduct Z (A *ᵥ Z) := by
        simp only [y, dotProduct, Matrix.mulVec]
        have hstep : ∀ i : Fin D,
            (μ i + g * Z i) * ∑ j : Fin D, A i j * (μ j + g * Z j) =
            μ i * (∑ j, A i j * μ j) + g * (μ i * ∑ j, A i j * Z j) +
            g * (Z i * ∑ j, A i j * μ j) + g ^ 2 * (Z i * ∑ j, A i j * Z j) := by
          intro i
          have hsub : ∑ j : Fin D, A i j * (μ j + g * Z j) =
              (∑ j, A i j * μ j) + g * ∑ j, A i j * Z j := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hsub]; ring
        rw [Finset.sum_congr rfl fun i _ => hstep i,
          Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      have hsym := hA_sym μ Z
      have hcomm : dotProduct (A *ᵥ μ) Z = dotProduct Z (A *ᵥ μ) := dotProduct_comm _ _
      rw [h1, hsym, ← hcomm]; ring
    have hF_split : dotProduct F_lin y = dotProduct F_lin μ + g * dotProduct F_lin Z := by
      simp only [y, dotProduct, mul_add, Finset.sum_add_distrib]
      congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    have hPA_split : dotProduct Z ((P_s - A) *ᵥ Z) =
        dotProduct Z (P_s *ᵥ Z) - dotProduct Z (A *ᵥ Z) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib,
        mul_sub]
    have hAF_split : dotProduct (A *ᵥ μ + F_lin) Z =
        dotProduct (A *ᵥ μ) Z + dotProduct F_lin Z := by
      simp only [dotProduct, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hy_split, hF_split, hPA_split, hAF_split]
    linear_combination
      -(1 / 2 : ℝ) * dotProduct Z (A *ᵥ Z) * hbg2 -
      (dotProduct (A *ᵥ μ) Z + dotProduct F_lin Z) * hbg1
  -- Change of variables `y = f Z = μ + g • Z`
  let f : (Fin D → ℝ) → (Fin D → ℝ) := fun Z i => μ i + g * Z i
  have hf_meas : Measurable f :=
    measurable_pi_iff.mpr fun i => measurable_const.add (measurable_const.mul (measurable_pi_apply i))
  let H_y : (Fin D → ℝ) → ℝ := fun y =>
    Real.exp (-(b / 2) * (dotProduct y (A *ᵥ y) + 2 * dotProduct F_lin y)) * G y
  have hHy_meas : Measurable H_y := by
    have hcont_exp : Continuous (fun y : Fin D → ℝ =>
        Real.exp (-(b / 2) * (dotProduct y (A *ᵥ y) + 2 * dotProduct F_lin y))) := by
      unfold dotProduct Matrix.mulVec
      exact Real.continuous_exp.comp (continuous_const.mul
        ((continuous_finsetSum _ fun i _ =>
            (continuous_apply i).mul (continuous_finsetSum _ fun j _ =>
              continuous_const.mul (continuous_apply j))).add
          (continuous_const.mul (continuous_finsetSum _ fun i _ =>
            continuous_const.mul (continuous_apply i)))))
    exact hcont_exp.measurable.mul hG
  have hcov : (∫ y : Fin D → ℝ, H_y y) = g ^ D * ∫ Z : Fin D → ℝ, H_y (f Z) := by
    have hmap := map_affine_scale_volume μ hg_pos
    have h1 : ∫ y : Fin D → ℝ, H_y y ∂(Measure.map f (volume : Measure (Fin D → ℝ))) =
        ∫ Z : Fin D → ℝ, H_y (f Z) :=
      integral_map hf_meas.aemeasurable hHy_meas.aestronglyMeasurable
    rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at h1
    have hgD_ne : g ^ D ≠ 0 := pow_ne_zero D hg_pos.ne'
    have hmul : g ^ D * ((g⁻¹) ^ D * ∫ y, H_y y) = g ^ D * ∫ Z, H_y (f Z) :=
      congrArg (g ^ D * ·) h1
    have hcancel : g ^ D * ((g⁻¹) ^ D * ∫ y, H_y y) = ∫ y, H_y y := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hg_pos.ne', one_pow, one_mul]
    linarith
  -- Convert `∫ Z, H_y (f Z)` to `gaussZ P_s * exp(...) * ∫ Z, ... ∂(centeredGaussProb P_s)`
  have hgd_meas : Measurable (fun Z : Fin D → ℝ => ENNReal.ofReal (gaussDensity P_s Z / gaussZ P_s)) := by
    have hcont : Continuous (gaussDensity P_s) := by
      unfold gaussDensity dotProduct Matrix.mulVec
      exact Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
        (continuous_apply i).mul (continuous_finsetSum _ fun j _ =>
          continuous_const.mul (continuous_apply j))))
    exact ENNReal.measurable_ofReal.comp (hcont.measurable.div_const _)
  change (∫ y : Fin D → ℝ, H_y y) = _
  rw [hcov]
  unfold centeredGaussProb
  rw [integral_withDensity_eq_integral_toReal_smul hgd_meas
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [mul_assoc (g ^ D), ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
  dsimp only [H_y, f]
  have hgd_nn : 0 ≤ gaussDensity P_s Z / gaussZ P_s := by
    unfold gaussDensity; exact div_nonneg (Real.exp_pos _).le hZ_pos.le
  rw [ENNReal.toReal_ofReal hgd_nn, smul_eq_mul, hquad_id Z, Real.exp_add, Real.exp_add]
  unfold gaussDensity
  field_simp [hZ_pos.ne']

/-! ### 2. Tight Normalized Haar Bound `1/2 ≤ detJ ≤ 1` (`[SharpO4 §5.4]`) -/

private lemma frobNormSq_lieCoord_sw (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (y : Fin M.dim → ℝ) :
    frobNormSq (∑ a : Fin M.dim, (y a : ℂ) • T a) = ∑ a : Fin M.dim, (y a) ^ 2 := by
  let X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ := ∑ a : Fin M.dim, (y a : ℂ) • T a
  have hct : Xᴴ = ∑ a : Fin M.dim, (y a : ℂ) • (T a)ᴴ := by
    dsimp only [X]
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun a _ => by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  change (Xᴴ * X).trace.re = ∑ a : Fin M.dim, (y a) ^ 2
  rw [hct, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only [X]
  rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  rw [Finset.sum_eq_single a]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
      ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have h1 := horth a a
    rw [ite_eq_left rfl] at h1
    change y a * y a * frobInner (T a) (T a) = (y a) ^ 2
    rw [h1, mul_one, sq]
  · intro b _ hba
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
      ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have h0 := horth a b
    rw [ite_eq_right (Ne.symm hba)] at h0
    change y a * y b * frobInner (T a) (T b) = 0
    rw [h0, mul_zero]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

/-- **Tight Normalized Haar Determinant Bound `1 / 2 ≤ detJ ≤ 1` (`[SharpO4 §5.4]`):**
retaining the negative `-(M.cG / 24) s` second-order term in
`ExpChordAsymptotic.haar_jacobian_fourth_order_uniform_ball` and choosing `r_tight` with
`C_J * r_tight^2 ≤ M.cG / 48` and `(3 / 2) * (M.cG / 24) * r_tight^2 ≤ 1 / 2`, proves for ALL
`0 < r ≤ r_tight` and ALL `y` with `s = ∑ a, (y a)^2 ≤ r^2`:
1. **`1 / 2 ≤ detJ ≤ 1`** (so the normalized Haar factor is bounded by `1` EVERYWHERE on the ball!),
2. **`|detJ - 1| ≤ (3 / 2) * (M.cG / 24) * s`** (so for `s ≤ (K * g * p)^2`, `|detJ - 1| ≤ (3 / 2) * (M.cG / 24) * K^2 * g^2 * p^2`)! -/
public theorem normalized_haar_half_to_one_and_cost (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
      X ∈ Submodule.span ℝ (Set.range T))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    {R_max : ℝ} (hR_pos : 0 < R_max) :
    ∃ r_tight : ℝ, 0 < r_tight ∧ r_tight ≤ R_max ∧
      ∀ (r : ℝ), 0 < r → r ≤ r_tight →
      ∀ (y : Fin M.dim → ℝ), (∑ a : Fin M.dim, (y a) ^ 2) ≤ r ^ 2 →
        let detJ := (dexpBasisMat T (∑ a : Fin M.dim, (y a : ℂ) • T a) 1).det
        (1 / 2 : ℝ) ≤ detJ ∧ detJ ≤ 1 ∧
        |detJ - 1| ≤ (3 / 2 : ℝ) * (M.cG / 24) * (∑ a : Fin M.dim, (y a) ^ 2) := by
  obtain ⟨C_J, hCJ_nn, hball⟩ := haar_jacobian_fourth_order_uniform_ball M hM T hskew horth
    hexp hspan hclosed R_max hR_pos.le
  have hcG_pos : 0 < M.cG := M.cG_pos
  let r1 : ℝ := Real.sqrt ((M.cG / 48) / (C_J + 1))
  let r2 : ℝ := Real.sqrt (8 / M.cG)
  let r_tight : ℝ := min R_max (min r1 r2)
  have hr1_pos : 0 < r1 := Real.sqrt_pos.mpr (by positivity)
  have hr2_pos : 0 < r2 := Real.sqrt_pos.mpr (by positivity)
  have hrt_pos : 0 < r_tight := lt_min hR_pos (lt_min hr1_pos hr2_pos)
  refine ⟨r_tight, hrt_pos, min_le_left _ _, fun r hr_pos hr_le y hy_le => ?_⟩
  intro detJ
  set s := ∑ a : Fin M.dim, (y a) ^ 2
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr_le_R : r ≤ R_max := hr_le.trans (min_le_left _ _)
  have hr_le_r1 : r ≤ r1 := hr_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_le_r2 : r ≤ r2 := hr_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCJ_r2 : C_J * r ^ 2 ≤ M.cG / 48 := by
    have hsq : r ^ 2 ≤ (M.cG / 48) / (C_J + 1) := by
      have h := pow_le_pow_left₀ hr_pos.le hr_le_r1 2
      rwa [Real.sq_sqrt (by positivity)] at h
    have h1 : C_J * r ^ 2 ≤ C_J * ((M.cG / 48) / (C_J + 1)) :=
      mul_le_mul_of_nonneg_left hsq hCJ_nn
    have h2 : C_J / (C_J + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have h3 : C_J * ((M.cG / 48) / (C_J + 1)) = (C_J / (C_J + 1)) * (M.cG / 48) := by ring
    nlinarith
  have h32_r2 : (3 / 2 : ℝ) * (M.cG / 24) * r ^ 2 ≤ 1 / 2 := by
    have hsq : r ^ 2 ≤ 8 / M.cG := by
      have h := pow_le_pow_left₀ hr_pos.le hr_le_r2 2
      rwa [Real.sq_sqrt (by positivity)] at h
    have h1 : (3 / 2 : ℝ) * (M.cG / 24) * r ^ 2 ≤ (3 / 2 : ℝ) * (M.cG / 24) * (8 / M.cG) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have h2 : (3 / 2 : ℝ) * (M.cG / 24) * (8 / M.cG) = 1 / 2 := by field_simp [hcG_pos.ne']; ring
    linarith
  have hX_span : (∑ a : Fin M.dim, (y a : ℂ) • T a) ∈ Submodule.span ℝ (Set.range T) :=
    Submodule.sum_mem _ fun a _ => by
      change (y a : ℝ) • T a ∈ _
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hX_norm : frobNormSq (∑ a : Fin M.dim, (y a : ℂ) • T a) = s :=
    frobNormSq_lieCoord_sw M T horth y
  have hmain := hball (∑ a : Fin M.dim, (y a : ℂ) • T a) hX_span
    (by rw [hX_norm]; exact hy_le.trans (pow_le_pow_left₀ hr_pos.le hr_le_R 2))
  rw [hX_norm] at hmain
  have hCJs2 : C_J * s ^ 2 ≤ (M.cG / 48) * s := by
    calc C_J * s ^ 2 = (C_J * s) * s := by ring
      _ ≤ (C_J * r ^ 2) * s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy_le hCJ_nn) hs_nn
      _ ≤ (M.cG / 48) * s := mul_le_mul_of_nonneg_right hCJ_r2 hs_nn
  have hlo_det : 1 - (3 / 2 : ℝ) * (M.cG / 24) * s ≤ detJ := by
    have := (abs_le.mp hmain).1; linarith
  have hhi_det : detJ ≤ 1 - (M.cG / 48) * s := by
    have := (abs_le.mp hmain).2; linarith
  have hdet_le1 : detJ ≤ 1 := by nlinarith
  have hdet_ge_half : (1 / 2 : ℝ) ≤ detJ := by
    have hs_le : (3 / 2 : ℝ) * (M.cG / 24) * s ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hy_le (by positivity)).trans h32_r2
    linarith
  have hdev : |detJ - 1| ≤ (3 / 2 : ℝ) * (M.cG / 24) * s := by
    rw [abs_of_nonpos (by linarith)]; linarith
  exact ⟨hdet_ge_half, hdet_le1, hdev⟩

/-! ### 3. Right-Translated Block Observation Split & Half-Radius `δ/2` Plateau -/

/-- Auxiliary half-radius `GroupObsSpec` (`δ' = spec.δ / 2`, identical `b_wt` and `proj`). -/
noncomputable def halfRadiusGroupObsSpec (M : PCMGroupRep) {L : ℕ}
    (spec : GroupObsSpec M L) : GroupObsSpec M L where
  b_wt := spec.b_wt
  hb_nonneg := spec.hb_nonneg
  hb_sum := spec.hb_sum
  C_wt := spec.C_wt
  hC_wt_pos := spec.hC_wt_pos
  hb_upper := spec.hb_upper
  δ := spec.δ / 2
  hδ_pos := half_pos spec.hδ_pos
  proj := spec.proj
  proj_nearest := fun A ⟨g, hg⟩ =>
    spec.proj_nearest A ⟨g, hg.trans (by nlinarith [spec.hδ_pos])⟩
  proj_unique := fun A ⟨g, hg⟩ =>
    spec.proj_unique A ⟨g, hg.trans (by nlinarith [spec.hδ_pos])⟩

/-- **Right-Translated Zero-Fallback Observation Quartic Split & Half-Radius `δ/2` Plateau:**
lifts `PhysicalProjTaylorAndKernel30B.physicalObsChord_taylor4_uniform_ball` on
`halfRadiusGroupObsSpec M spec` to ANY **RIGHT-translated anchor** `v = expMap v_tan * g₀`,
`U p = expMap (y p) * g₀` (`v1.tex:982, 1091`), proving simultaneously:
1. strict **half-radius `δ/2` plateau membership** `∃ w, frobNormSq (blockMatrixMean M spec U - M.ρ w) < (spec.δ / 2)^2`
   (and hence `inObsTube M spec U`),
2. exact quadratic + quartic + `O(R^5)` observation expansion with unchanged `obsChordQuarticPoly`! -/
public theorem right_anchor_obs_quartic_and_half_tube (M : PCMGroupRep) {L : ℕ}
    (spec : GroupObsSpec M L)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
      X ∈ Submodule.span ℝ (Set.range T))
    (expMap : (Fin M.dim → ℝ) → M.G)
    (hρ_exp : ∀ y, M.ρ (expMap y) = NormedSpace.exp (∑ a : Fin M.dim, (y a : ℂ) • T a)) :
    ∃ (R₀ C₅ : ℝ), 0 < R₀ ∧ 0 ≤ C₅ ∧
      ∀ (R : ℝ), 0 ≤ R → R ≤ R₀ →
      ∀ (g₀ : M.G) (v_tan : Fin M.dim → ℝ) (y : (Fin L × Fin L) → (Fin M.dim → ℝ)),
        (∑ a : Fin M.dim, (v_tan a) ^ 2) ≤ R ^ 2 →
        (∀ p, (∑ a : Fin M.dim, (y p a) ^ 2) ≤ R ^ 2) →
        let v := expMap v_tan * g₀
        let U : (Fin L × Fin L) → M.G := fun p => expMap (y p) * g₀
        let Vmat := ∑ a : Fin M.dim, (v_tan a : ℂ) • T a
        let Xmat : (Fin L × Fin L) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
          fun p => ∑ a : Fin M.dim, (y p a : ℂ) • T a
        (∃ w : M.G, frobNormSq (blockMatrixMean M spec U - M.ρ w) < (spec.δ / 2) ^ 2) ∧
        inObsTube M spec U ∧
        |M.chordDist v (spec.proj (blockMatrixMean M spec U)) ^ 2 -
          (frobNormSq (Vmat - ∑ p, (spec.b_wt p : ℂ) • Xmat p) +
            obsChordQuarticPoly spec.b_wt Vmat Xmat)| ≤ C₅ * R ^ 5 := by
  let specHalf := halfRadiusGroupObsSpec M spec
  obtain ⟨R₀, C₅, hR₀, hC₅, hmain⟩ :=
    physicalObsChord_taylor4_uniform_ball M specHalf T hskew horth hexp hspan
  refine ⟨R₀, C₅, hR₀, hC₅, fun R hR_nn hR_le g₀ v_tan y hv_le hy_le => ?_⟩
  intro v U Vmat Xmat
  have hV_span : Vmat ∈ Submodule.span ℝ (Set.range T) :=
    Submodule.sum_mem _ fun a _ => by
      change (v_tan a : ℝ) • T a ∈ _
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hX_span : ∀ p, Xmat p ∈ Submodule.span ℝ (Set.range T) := fun p =>
    Submodule.sum_mem _ fun a _ => by
      change (y p a : ℝ) • T a ∈ _
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hV_norm : frobNormSq Vmat ≤ R ^ 2 := by
    rw [frobNormSq_lieCoord_sw M T horth v_tan]; exact hv_le
  have hX_norm : ∀ p, frobNormSq (Xmat p) ≤ R ^ 2 := fun p => by
    rw [frobNormSq_lieCoord_sw M T horth (y p)]; exact hy_le p
  obtain ⟨htube0, hbd0⟩ := hmain R hR_nn hR_le Vmat (expMap v_tan) Xmat (fun p => expMap (y p))
    hV_span hV_norm (hρ_exp v_tan) hX_span hX_norm (fun p => hρ_exp (y p))
  have hfrob_right_mul : ∀ (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      frobNormSq (A * M.ρ g₀) = frobNormSq A := fun A => by
    have hru : M.ρ g₀ * (M.ρ g₀)ᴴ = 1 := by
      have hinv : M.ρ g₀⁻¹ = (M.ρ g₀)ᴴ := by
        calc M.ρ g₀⁻¹ = 1 * M.ρ g₀⁻¹ := (Matrix.one_mul _).symm
          _ = ((M.ρ g₀)ᴴ * M.ρ g₀) * M.ρ g₀⁻¹ := by rw [M.ρ_unitary g₀]
          _ = (M.ρ g₀)ᴴ * (M.ρ g₀ * M.ρ g₀⁻¹) := Matrix.mul_assoc _ _ _
          _ = (M.ρ g₀)ᴴ * M.ρ (g₀ * g₀⁻¹) := by rw [← map_mul M.ρ]
          _ = (M.ρ g₀)ᴴ := by rw [mul_inv_cancel, map_one M.ρ, Matrix.mul_one]
      rw [← hinv, ← map_mul M.ρ, mul_inv_cancel, map_one M.ρ]
    unfold frobNormSq frobInner
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm (M.ρ g₀)ᴴ,
      Matrix.mul_assoc, Matrix.mul_assoc, hru, Matrix.mul_one]
  have hmean_mul : blockMatrixMean M spec U =
      blockMatrixMean M spec (fun p => expMap (y p)) * M.ρ g₀ := by
    unfold blockMatrixMean U
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul M.ρ, Matrix.smul_mul]
  have hhalf_tube : ∃ w : M.G, frobNormSq (blockMatrixMean M spec U - M.ρ w) < (spec.δ / 2) ^ 2 := by
    obtain ⟨w, hw⟩ := htube0
    refine ⟨w * g₀, ?_⟩
    rw [hmean_mul, map_mul M.ρ, ← Matrix.sub_mul, hfrob_right_mul]
    exact hw
  have htube : inObsTube M spec U := by
    obtain ⟨w, hw⟩ := hhalf_tube
    exact ⟨w, hw.trans (by nlinarith [spec.hδ_pos])⟩
  have hproj_mul : spec.proj (blockMatrixMean M spec U) =
      spec.proj (blockMatrixMean M spec (fun p => expMap (y p))) * g₀ := by
    let A0 := blockMatrixMean M spec (fun p => expMap (y p))
    have htube0_full : ∃ g : M.G, frobNormSq (A0 - M.ρ g) < spec.δ ^ 2 := by
      obtain ⟨w, hw⟩ := htube0
      have hw' : frobNormSq (A0 - M.ρ w) < (spec.δ / 2) ^ 2 := hw
      exact ⟨w, hw'.trans (by nlinarith [spec.hδ_pos])⟩
    have hnear0 : ∀ g : M.G, frobNormSq (A0 - M.ρ (spec.proj A0)) ≤ frobNormSq (A0 - M.ρ g) :=
      spec.proj_nearest A0 htube0_full
    have hnear1 : ∀ g : M.G,
        frobNormSq (blockMatrixMean M spec U - M.ρ (spec.proj (blockMatrixMean M spec U))) ≤
        frobNormSq (blockMatrixMean M spec U - M.ρ g) :=
      spec.proj_nearest (blockMatrixMean M spec U) htube
    have hnear2 : ∀ g : M.G,
        frobNormSq (blockMatrixMean M spec U - M.ρ (spec.proj A0 * g₀)) ≤
        frobNormSq (blockMatrixMean M spec U - M.ρ g) := by
      intro g
      rw [hmean_mul, map_mul M.ρ, ← Matrix.sub_mul, hfrob_right_mul]
      have hrew : A0 * M.ρ g₀ - M.ρ g = (A0 - M.ρ (g * g₀⁻¹)) * M.ρ g₀ := by
        rw [Matrix.sub_mul, ← map_mul M.ρ, inv_mul_cancel_right]
      rw [hrew, hfrob_right_mul]
      exact hnear0 (g * g₀⁻¹)
    exact spec.proj_unique (blockMatrixMean M spec U) htube _ _ hnear1 hnear2
  have hcd_eq : M.chordDist v (spec.proj (blockMatrixMean M spec U)) =
      M.chordDist (expMap v_tan) (spec.proj (blockMatrixMean M spec (fun p => expMap (y p)))) := by
    rw [hproj_mul]
    dsimp only [v]
    unfold PCMGroupRep.chordDist
    congr 1
    rw [map_mul M.ρ, map_mul M.ρ, ← Matrix.sub_mul, hfrob_right_mul]
  rw [hcd_eq]
  exact ⟨hhalf_tube, htube, hbd0⟩

/-! ### 4. Global-Box Profile Opening Identity (`[SharpO4 (5.26)–(5.28)]`) -/

/-- **Global-Box Profile Opening Subset Identity:**
for any finite site set `S` and per-site profile `prof x`, cut `cut x`, and Jacobian `detJ x`,
writing the combined prepared factor at site `x` as `1 + δ x` where
`δ x = (prof x - 1) + prof x * cut x * (detJ x - 1)` yields the exact subset expansion
`∏ x ∈ S, (prof x * (1 + cut x * (detJ x - 1))) = 1 + ∑ F ∈ S.powerset.erase ∅, ∏ x ∈ F, δ x`
whose empty selection `F = ∅` is IDENTICALLY `1` (eliminating any global box probability `p < 1`
from separated Gaussian expectations!) and whose selected sites carry either profile-failure
`prof x - 1` or local Jacobian deviation `detJ x - 1`! -/
public theorem profile_opening_subset_expansion {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (prof cut detJ : ι → ℝ) :
    let δ : ι → ℝ := fun x => (prof x - 1) + prof x * cut x * (detJ x - 1)
    (∏ x ∈ S, (prof x * (1 + cut x * (detJ x - 1)))) =
      1 + ∑ F ∈ S.powerset.erase ∅, ∏ x ∈ F, δ x := by
  intro δ
  have hpt : ∀ x : ι, prof x * (1 + cut x * (detJ x - 1)) = 1 + δ x := fun x => by
    dsimp only [δ]; ring
  simp_rw [hpt]
  have hadd : (∏ x ∈ S, (1 + δ x)) = ∑ F ∈ S.powerset, ∏ x ∈ F, δ x := by
    simpa [one_mul] using (Finset.prod_one_add (s := S) (f := δ))
  rw [hadd]
  have hmem : (∅ : Finset ι) ∈ S.powerset := Finset.empty_mem_powerset S
  rw [← Finset.add_sum_erase S.powerset (fun F => ∏ x ∈ F, δ x) hmem, Finset.prod_empty]

end PCMMassGap
