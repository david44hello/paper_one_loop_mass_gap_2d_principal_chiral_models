-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvVertexBase30B
public import PCMMassGap.Proofs.SectionThreeGasSpinsCalc30B
public import PCMMassGap.Proofs.SectionThreeReserveExp30B
public import PCMMassGap.Proofs.SectionThreeOrbitProj30B
import Mathlib

/-!
# Section 3, the gas of one step: exponential coordinates of the output spins near a block
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical Filter

/-! ### Spins near the identity -/

/-- An entry of a matrix is at most its Hilbert-Schmidt norm. -/
lemma envx_entry_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) : ‖A i j‖ ≤ Real.sqrt (frobNormSq A) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [frobNormSq_eq_sum_oc, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h1 := Finset.single_le_sum (f := fun j' => ∑ i', ((A i' j').re ^ 2 + (A i' j').im ^ 2))
    (fun j' _ => Finset.sum_nonneg fun i' _ => by positivity) (Finset.mem_univ j)
  have h2 := Finset.single_le_sum (f := fun i' => (A i' j).re ^ 2 + (A i' j).im ^ 2)
    (fun i' _ => by positivity) (Finset.mem_univ i)
  have h3 := h2.trans h1
  refine le_trans (le_of_eq (by ring)) h3

/-- A spin with chord zero from the identity is the identity. -/
lemma envx_chord_eq {M : PCMGroupRep} {g : M.G} (h : M.chordDist g 1 = 0) : g = 1 := by
  refine M.ρ_faithful ?_
  ext i j
  have h1 := envx_entry_le (M.ρ g - M.ρ 1) i j
  change ‖M.ρ g i j - M.ρ 1 i j‖ ≤ M.chordDist g 1 at h1
  rw [h] at h1
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h1)

/-- A small chord means that the spin is near the identity. -/
lemma envx_near_one {M : PCMGroupRep} {U : Set M.G} (hU : U ∈ 𝓝 (1 : M.G)) :
    ∃ r : ℝ, 0 < r ∧ ∀ g, M.chordDist g 1 ≤ r → g ∈ U := by
  obtain ⟨O, hOU, hO, h1⟩ := mem_nhds_iff.mp hU
  have hc : Continuous fun g : M.G => M.chordDist g 1 := by
    have h : Continuous fun g : M.G => M.ρ g - M.ρ 1 := M.ρ_continuous.sub continuous_const
    have hentry : ∀ i j, Continuous fun g : M.G => (M.ρ g - M.ρ 1) i j := fun i j =>
      (continuous_apply j).comp ((continuous_apply i).comp h)
    have h2 : (fun g : M.G => M.chordDist g 1) = fun g => Real.sqrt (∑ i, ∑ j,
        (((M.ρ g - M.ρ 1) j i).re ^ 2 + ((M.ρ g - M.ρ 1) j i).im ^ 2)) := funext fun g => by
      unfold PCMGroupRep.chordDist; rw [frobNormSq_eq_sum_oc]
    rw [h2]
    refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_)
    exact ((Complex.continuous_re.comp (hentry j i)).pow 2).add ((Complex.continuous_im.comp (hentry j i)).pow 2)
  rcases (Oᶜ).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun g _ => hOU (by rw [Set.compl_empty_iff.mp he]; trivial)⟩
  · obtain ⟨g₀, hg₀, hmin⟩ := hO.isClosed_compl.isCompact.exists_isMinOn hne hc.continuousOn
    have h0 : 0 < M.chordDist g₀ 1 := by
      refine lt_of_le_of_ne (Real.sqrt_nonneg _) fun h => hg₀ ?_
      rw [envx_chord_eq h.symm]; exact h1
    refine ⟨M.chordDist g₀ 1 / 2, by positivity, fun g hg => ?_⟩
    by_contra h
    have h3 : M.chordDist g₀ 1 ≤ M.chordDist g 1 := hmin fun h4 : g ∈ O => h (hOU h4)
    linarith

namespace LogCurve

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-- The operator norm is at most a multiple of the Hilbert-Schmidt norm. -/
lemma envx_opNorm_le (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : ‖A‖ ≤ M.repDim * Real.sqrt (frobNormSq A) := by
  have h0 : 0 ≤ M.repDim * Real.sqrt (frobNormSq A) := by positivity
  have h2 : ∀ i, ((∑ j, ‖A i j‖₊ : NNReal) : ℝ) ≤ M.repDim * Real.sqrt (frobNormSq A) := fun i => by
    rw [NNReal.coe_sum]
    refine (Finset.sum_le_sum fun j _ => envx_entry_le A i j).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : (Finset.univ.sup fun i => ∑ j, ‖A i j‖₊) ≤ (⟨M.repDim * Real.sqrt (frobNormSq A), h0⟩ : NNReal) :=
    Finset.sup_le fun i _ => NNReal.coe_le_coe.mp (h2 i)
  rw [Matrix.linfty_opNorm_def]
  exact NNReal.coe_le_coe.mpr h1

/-- The coordinates of a spin near the identity are at most a constant times its chord. -/
lemma envx_psi_bound (hT : IsLieFrame M T) (ch : LieChart M T) : ∃ r C : ℝ, 0 < r ∧ 1 ≤ C ∧
    ∀ g : M.G, M.chordDist g 1 ≤ r → g ∈ ch.W₀ ∧ ‖ch.psi g‖ ≤ C * M.chordDist g 1 := by
  obtain ⟨F, hF, hFe⟩ := exists_smooth_log hT ch
  obtain ⟨K, t, ht, hK⟩ := (hF.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 8)).exists_lipschitzOnWith
  obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.mp ht
  obtain ⟨r, hr, hrU⟩ := envx_near_one (Filter.inter_mem hFe (ch.W₀_open.mem_nhds ch.one_mem))
  have hF1 : F 1 = 0 := by
    have h1 := hFe.self_of_nhds
    rw [map_one] at h1
    rw [← h1]
    have h2 := (ch.psi_exp 0 (Metric.mem_ball_self ch.r₀_pos)).2
    rwa [expG_zero] at h2
  have hN : (0 : ℝ) ≤ M.repDim := Nat.cast_nonneg _
  refine ⟨min r (ε / (M.repDim + 1) / 2), 1 + K * M.repDim, lt_min hr (by positivity),
    le_add_of_nonneg_right (by positivity), fun g hg => ?_⟩
  have hc : 0 ≤ M.chordDist g 1 := Real.sqrt_nonneg _
  obtain ⟨h1, h2⟩ := hrU g (hg.trans (min_le_left _ _))
  have h3 : ‖M.ρ g - 1‖ ≤ M.repDim * M.chordDist g 1 := by
    have h4 := envx_opNorm_le (M.ρ g - 1)
    unfold PCMGroupRep.chordDist
    rwa [map_one]
  have h5 : ‖M.ρ g - 1‖ < ε := by
    refine h3.trans_lt ?_
    have h6 := hg.trans (min_le_right _ _)
    have h7 : (M.repDim + 1) * (ε / (M.repDim + 1) / 2) = ε / 2 := by field_simp
    have h8 : M.repDim * M.chordDist g 1 ≤ (M.repDim + 1) * (ε / (M.repDim + 1) / 2) :=
      mul_le_mul (by linarith) h6 hc (by linarith)
    linarith
  have h9 := hK.dist_le_mul (M.ρ g) (hεt (mem_ball_iff_norm.mpr h5)) 1 (mem_of_mem_nhds ht)
  rw [hF1, dist_zero_right, dist_eq_norm] at h9
  refine ⟨h2, ?_⟩
  have h1' : ch.psi g = F (M.ρ g) := h1
  rw [h1']
  calc ‖F (M.ρ g)‖ ≤ K * (M.repDim * M.chordDist g 1) := h9.trans (mul_le_mul_of_nonneg_left h3 K.2)
    _ ≤ (1 + K * M.repDim) * M.chordDist g 1 := by nlinarith

/-- The logarithm of `exp a exp ξ exp(-c)` as a function of three vectors: smooth near `0`, and the identity in
`ξ`. -/
lemma envx_log_fun (hT : IsLieFrame M T) (ch : LieChart M T) : ∃ (G : Three M → Fin M.dim → ℝ) (r K : ℝ),
    0 < r ∧ 1 ≤ K ∧ (∀ p ∈ Metric.ball (0 : Three M) r, ContDiffAt ℝ 8 G p ∧
      (∀ j : ℕ, j ≤ 8 → ‖iteratedFDeriv ℝ j G p‖ ≤ K) ∧
      expG M T (G p) = expG M T p.1 * expG M T p.2.1 * (expG M T p.2.2)⁻¹) ∧
    ∀ g ∈ ch.W₀, G (0, ch.psi g, 0) = ch.psi g := by
  obtain ⟨r, hr, hsm, hlog⟩ := exists_ball_logThree hT ch
  let e : EuclideanSpace ℝ (Fin M.dim) →L[ℝ] (Fin M.dim → ℝ) :=
    ((EuclideanSpace.equiv (Fin M.dim) ℝ) : EuclideanSpace ℝ (Fin M.dim) →L[ℝ] (Fin M.dim → ℝ))
  have hG : ContDiffAt ℝ 8 (fun p => e (logThree ch p)) 0 :=
    e.contDiff.contDiffAt.comp (0 : Three M) (hsm.contDiffAt (Metric.ball_mem_nhds _ hr))
  obtain ⟨ρ₁, K, hρ₁, hK, hb⟩ := envv_local_bound hG
  refine ⟨fun p => e (logThree ch p), min r ρ₁, K, lt_min hr hρ₁, hK, fun p hp => ?_, fun g hg => ?_⟩
  · obtain ⟨h1, h2⟩ := hb p (Metric.ball_subset_ball (min_le_right _ _) hp)
    exact ⟨h1, h2, hlog p (Metric.ball_subset_ball (min_le_left _ _) hp)⟩
  · change ch.psi (expG M T 0 * expG M T (ch.psi g) * (expG M T 0)⁻¹) = ch.psi g
    rw [expG_zero, one_mul, inv_one, mul_one, (ch.exp_psi g hg).2]

end LogCurve

/-! ### The coordinates -/

/-- **Coordinates of moved output spins.** If the chords near `Y₀` are at most `t₁` and the spins there are moved by at
most `w`, then the spins within `k` of `Y₀` are `exp(y) V_{Y₀}`, where `y` has size `C k t₁` and each derivative
of order `j` is at most `(C r w) ^ j`. -/
theorem envv_chart {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hT : IsLieFrame M T)
    (ch : LieChart M T) : ∃ r₁ C : ℝ, 0 < r₁ ∧ 1 ≤ C ∧ ∀ {m : ℕ} [NeZero m] (Y₀ : TorusSite m) (k : ℕ) (t₁ w : ℝ),
      0 < t₁ → 0 ≤ w → ∀ (r : ℕ) (v : Fin r → TorusSite m → Fin M.dim → ℝ) (V : TorusConfig M m),
      (∀ (z : TorusSite m) (d : Bool), torusSiteDist m z Y₀ ≤ k → torusBondChord M m V (z, d) ≤ t₁) →
      (∀ i Y a, torusSiteDist m Y Y₀ ≤ k → |v i Y a| ≤ w) → (k + 1) * t₁ ≤ r₁ →
      ∃ y : (Fin r → ℝ) → TorusSite m → Fin M.dim → ℝ,
        (∀ Y, ContDiffAt ℝ 8 (fun θ => y θ Y) 0 ∧ ‖y 0 Y‖ ≤ C * ((k + 1) * t₁) ∧
          ∀ j : ℕ, 1 ≤ j → j ≤ 8 → ‖iteratedFDeriv ℝ j (fun θ => y θ Y) 0‖ ≤ (C * (r * w)) ^ j) ∧
        ∀ Y, torusSiteDist m Y Y₀ ≤ k → ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ),
          moveCfg M T v θ V Y = expG M T (y θ Y) * moveCfg M T v θ V Y₀ := by
  obtain ⟨r₀, C₀, hr₀, hC₀, hψ⟩ := LogCurve.envx_psi_bound hT ch
  obtain ⟨G, r₂, K, hr₂, hK, hG, hG0⟩ := LogCurve.envx_log_fun hT ch
  have hC0 : 0 < C₀ := zero_lt_one.trans_le hC₀
  refine ⟨min r₀ (r₂ / (2 * C₀)), C₀ + K, lt_min hr₀ (by positivity), by linarith, ?_⟩
  intro m _ Y₀ k t₁ w ht₁ hw r v V hV hv hkt
  have hkt0 : 0 ≤ (k + 1) * t₁ := by positivity
  have hchord : ∀ Y, torusSiteDist m Y Y₀ ≤ k → M.chordDist (V Y * (V Y₀)⁻¹) 1 ≤ (k + 1) * t₁ := fun Y hY => by
    have h1 := chord_path V ht₁.le Y₀ k hV k le_rfl Y hY
    have h2 := chordDist_mul_right M (V Y) (V Y₀) (V Y₀)⁻¹
    rw [mul_inv_cancel] at h2
    rw [h2]
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) ht₁.le)
  let ξ₀ : TorusSite m → Fin M.dim → ℝ := fun Y => ch.psi (V Y * (V Y₀)⁻¹)
  have hξ : ∀ Y, torusSiteDist m Y Y₀ ≤ k → V Y * (V Y₀)⁻¹ ∈ ch.W₀ ∧ ‖ξ₀ Y‖ ≤ C₀ * ((k + 1) * t₁) := fun Y hY => by
    obtain ⟨h1, h2⟩ := hψ _ ((hchord Y hY).trans (hkt.trans (min_le_left _ _)))
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (hchord Y hY) hC0.le)⟩
  let ι : Extract.Two M →L[ℝ] LogCurve.Three M :=
    (ContinuousLinearMap.fst ℝ _ _).prod ((0 : Extract.Two M →L[ℝ] (Fin M.dim → ℝ)).prod (ContinuousLinearMap.snd ℝ _ _))
  have hι : ‖ι‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c => ?_
    rw [one_mul]
    change ‖((c.1, (0, c.2)) : LogCurve.Three M)‖ ≤ ‖c‖
    simp only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg c.2), le_refl]
  let J : TorusSite m → (Fin r → ℝ) →L[ℝ] LogCurve.Three M := fun Y =>
    ι.comp (Extract.dirL (M := M) (fun i => v i Y) (fun i => v i Y₀))
  have hJ : ∀ Y, torusSiteDist m Y Y₀ ≤ k → ‖J Y‖ ≤ r * w := fun Y hY => by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h1 : ‖Extract.dirL (M := M) (fun i => v i Y) (fun i => v i Y₀)‖ ≤ r * w :=
      spin_dirL_le _ _ hw (fun i a => hv i Y a hY)
        fun i a => hv i Y₀ a (by rw [torusSiteDist_self]; exact Nat.zero_le _)
    exact (mul_le_mul hι h1 (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
  let p₀ : TorusSite m → LogCurve.Three M := fun Y => (0, ξ₀ Y, 0)
  have hp₀ : ∀ Y, torusSiteDist m Y Y₀ ≤ k → p₀ Y ∈ Metric.ball (0 : LogCurve.Three M) r₂ := fun Y hY => by
    rw [mem_ball_zero_iff]
    have h1 : ‖p₀ Y‖ = ‖ξ₀ Y‖ := by
      simp only [p₀, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg (ξ₀ Y)), max_eq_right (norm_nonneg (ξ₀ Y))]
    rw [h1]
    refine (hξ Y hY).2.trans_lt ?_
    have h2 := mul_le_mul_of_nonneg_left (hkt.trans (min_le_right _ _)) hC0.le
    have h3 : C₀ * (r₂ / (2 * C₀)) = r₂ / 2 := by field_simp
    linarith
  let y : (Fin r → ℝ) → TorusSite m → Fin M.dim → ℝ := fun θ Y =>
    if torusSiteDist m Y Y₀ ≤ k then G (p₀ Y + J Y θ) else 0
  have hy : ∀ Y, torusSiteDist m Y Y₀ ≤ k → (fun θ => y θ Y) = (fun q => G (p₀ Y + q)) ∘ J Y := fun Y hY =>
    funext fun θ => ite_eq_left hY
  have hy' : ∀ Y, ¬ torusSiteDist m Y Y₀ ≤ k → (fun θ => y θ Y) = fun _ => 0 := fun Y hY =>
    funext fun θ => ite_eq_right hY
  refine ⟨y, fun Y => ?_, fun Y hY => ?_⟩
  · by_cases hY : torusSiteDist m Y Y₀ ≤ k
    · obtain ⟨g1, g2, -⟩ := hG _ (hp₀ Y hY)
      have hg : ContDiffAt ℝ 8 (fun q => G (p₀ Y + q)) (J Y 0) := by
        have h1 : ContDiffAt ℝ 8 G (p₀ Y + J Y 0) := by rw [map_zero, add_zero]; exact g1
        exact h1.comp (J Y 0) (contDiffAt_const.add contDiffAt_id)
      refine ⟨?_, ?_, fun j hj1 hj => ?_⟩
      · rw [hy Y hY]; exact hg.comp 0 (J Y).contDiff.contDiffAt
      · have h1 : y 0 Y = ξ₀ Y := by
          change (fun θ => y θ Y) 0 = _
          rw [hy Y hY, Function.comp_apply, map_zero, add_zero]
          exact hG0 _ (hξ Y hY).1
        rw [h1]
        exact (hξ Y hY).2.trans (mul_le_mul_of_nonneg_right (by linarith) hkt0)
      · rw [hy Y hY]
        have h1 := spin_comp_linear (J Y) hg hj
        rw [map_zero, iteratedFDeriv_comp_add_left, add_zero] at h1
        refine h1.trans ?_
        have h2 : K ≤ (C₀ + K) ^ j := (by linarith : K ≤ C₀ + K).trans (le_self_pow₀ (by linarith) (by omega))
        rw [mul_pow]
        exact mul_le_mul ((g2 j hj).trans h2) (pow_le_pow_left₀ (norm_nonneg _) (hJ Y hY) j) (by positivity)
          (pow_nonneg (by linarith) j)
    · refine ⟨?_, ?_, fun j hj1 hj => ?_⟩
      · rw [hy' Y hY]; exact contDiffAt_const
      · have h1 : y 0 Y = 0 := ite_eq_right hY
        rw [h1, norm_zero]
        exact mul_nonneg (by linarith) hkt0
      · rw [hy' Y hY, iteratedFDeriv_const_of_ne (by omega : j ≠ 0), Pi.zero_apply, norm_zero]
        exact pow_nonneg (mul_nonneg (by linarith) (by positivity)) j
  · have h1 : Tendsto (fun θ => p₀ Y + J Y θ) (𝓝 0) (𝓝 (p₀ Y)) := by
      have h2 : ContinuousAt (fun θ => p₀ Y + J Y θ) 0 := (continuous_const.add (J Y).continuous).continuousAt
      rwa [ContinuousAt, map_zero, add_zero] at h2
    filter_upwards [h1.eventually (Metric.isOpen_ball.mem_nhds (hp₀ Y hY))] with θ hθ
    have h3 := (hG _ hθ).2.2
    have h4 : y θ Y = G (p₀ Y + J Y θ) := ite_eq_left hY
    have e1 : (p₀ Y + J Y θ).1 = fun a => ∑ i, θ i * v i Y a := zero_add _
    have e2 : (p₀ Y + J Y θ).2.1 = ξ₀ Y := add_zero _
    have e3 : (p₀ Y + J Y θ).2.2 = fun a => ∑ i, θ i * v i Y₀ a := zero_add _
    have e4 : expG M T (ξ₀ Y) = V Y * (V Y₀)⁻¹ := (ch.exp_psi _ (hξ Y hY).1).2
    rw [h4, h3, e1, e2, e3, e4]
    unfold moveCfg
    group

end PCMMassGap
