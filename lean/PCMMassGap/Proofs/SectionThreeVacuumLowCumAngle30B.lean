-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumChartJet30B
import Mathlib

/-!
# Section 3, the vacuum part: from moved spins to normalized angles

* `vacl_ratio_chart`: the logarithm of `exp(a) exp(-b)` is a smooth function of `a`, `b` near zero.
* `vacl_exp_lip`: the exponential is Lipschitz near zero, in the chord metric.
* `vacl_many_dirs`: derivatives in many directions from derivatives in at most eight directions.
* `vacl_angle_jet`: eight derivatives along moved spins give eight derivatives in the normalized angles.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ContDiff Topology
open MeasureTheory Classical Filter
open Extract (lie lieL pairL sandwich)

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-! ### 1. The ratio of two exponentials -/

/-- **The logarithm of a ratio.** -/
theorem vacl_ratio_chart (hT : IsLieFrame M T) :
    ∃ (Lam : (Fin M.dim → ℝ) × (Fin M.dim → ℝ) → Fin M.dim → ℝ) (r C : ℝ), 0 < r ∧ 1 ≤ C ∧
      ContDiffOn ℝ 8 Lam (Metric.ball 0 r) ∧
      (∀ p ∈ Metric.ball (0 : (Fin M.dim → ℝ) × (Fin M.dim → ℝ)) r, ∀ i : ℕ, i ≤ 8 → ‖iteratedFDeriv ℝ i Lam p‖ ≤ C) ∧
      (∀ b, Lam (b, b) = 0) ∧
      ∀ p ∈ Metric.ball (0 : (Fin M.dim → ℝ) × (Fin M.dim → ℝ)) r,
        expG M T (Lam p) * expG M T p.2 = expG M T p.1 := by
  obtain ⟨Lg, r₁, C₁, hr₁, hC₁, hLg, hLd, hLn, hLe⟩ := exists_logChart hT
  let W : (Fin M.dim → ℝ) × (Fin M.dim → ℝ) → Fin M.dim → ℝ := fun p => tanCoord T (expG M T p.1 * (expG M T p.2)⁻¹)
  have hW : W = fun p => sandVec (M := M) T 1 p - fun a => frobInner (T a) 1 := by
    funext p a
    have h1 := Extract.rel_move hT (T a) (1, 0) (r := 1)
      (fun _ x => if x = (1, 0) then p.1 else p.2) (fun _ => 1) (fun _ => 1)
    have h2 : ∀ y : Fin M.dim → ℝ, (fun a => ∑ _i : Fin 1, (1 : ℝ) * y a) = y := fun y => by funext a; simp
    have h3 : ((0, 0) : LatticeSite) ≠ (1, 0) := by decide
    simp only [Extract.rel, moveCfg, ite_true, h3, ite_false, h2, mul_one, inv_one, map_one, Extract.rho_rel] at h1
    exact h1
  have hWc : ContDiff ℝ 8 W := by rw [hW]; exact (contDiff_sandVec T 1).sub contDiff_const
  have hW0 : ∀ b, W (b, b) = 0 := fun b => by
    funext a
    simp only [W, mul_inv_cancel]
    simp only [tanCoord, map_one, sub_self]
    exact (pairL (T a)).map_zero
  -- a neighborhood on which the chart applies
  have hchord : Continuous fun p : (Fin M.dim → ℝ) × (Fin M.dim → ℝ) =>
      M.chordDist (expG M T p.1 * (expG M T p.2)⁻¹) 1 :=
    (continuous_chord_one M).comp (((vac_continuous_expG hT).comp continuous_fst).mul
      ((vac_continuous_expG hT).comp continuous_snd).inv)
  have h0 : M.chordDist (expG M T (0 : (Fin M.dim → ℝ) × (Fin M.dim → ℝ)).1 *
      (expG M T (0 : (Fin M.dim → ℝ) × (Fin M.dim → ℝ)).2)⁻¹) 1 < r₁ := by
    have h1 : expG M T (0 : (Fin M.dim → ℝ) × (Fin M.dim → ℝ)).1 *
        (expG M T (0 : (Fin M.dim → ℝ) × (Fin M.dim → ℝ)).2)⁻¹ = 1 := by simp
    rw [h1, chordDist_self']; exact hr₁
  obtain ⟨r₂, hr₂, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hchord continuous_const) 0 h0
  have hin : ∀ p ∈ Metric.ball (0 : (Fin M.dim → ℝ) × (Fin M.dim → ℝ)) r₂, W p ∈ Metric.ball (0 : Fin M.dim → ℝ) r₁ ∧
      expG M T (Lg (W p)) = expG M T p.1 * (expG M T p.2)⁻¹ := fun p hp => hLe _ (hball hp)
  have hcomp : ContDiffOn ℝ 8 (fun p => Lg (W p)) (Metric.ball 0 r₂) :=
    hLg.comp hWc.contDiffOn fun p hp => (hin p hp).1
  -- bounds on a smaller ball
  have hsub : Metric.closedBall (0 : (Fin M.dim → ℝ) × (Fin M.dim → ℝ)) (r₂ / 2) ⊆ Metric.ball 0 r₂ :=
    Metric.closedBall_subset_ball (by linarith)
  have hbd : ∀ i ∈ Finset.range 9, ∃ K : ℝ, 0 ≤ K ∧
      ∀ p ∈ Metric.closedBall (0 : (Fin M.dim → ℝ) × (Fin M.dim → ℝ)) (r₂ / 2),
        ‖iteratedFDeriv ℝ i (fun p => Lg (W p)) p‖ ≤ K := by
    intro i hi
    have hi' : ((i : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast (Finset.mem_range_succ_iff.mp hi)
    have h2 : ContinuousOn (iteratedFDeriv ℝ i fun p => Lg (W p)) (Metric.ball 0 r₂) :=
      (hcomp.continuousOn_iteratedFDerivWithin hi' Metric.isOpen_ball.uniqueDiffOn).congr fun w hw =>
        (iteratedFDerivWithin_of_isOpen i Metric.isOpen_ball hw).symm
    obtain ⟨K, hK⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn (h2.mono hsub)
    exact ⟨max K 0, le_max_right _ _, fun w hw => (hK w hw).trans (le_max_left _ _)⟩
  choose! K hK0 hK using hbd
  have hLg0 : Lg 0 = 0 := by
    have h1 := hLn 0 (Metric.mem_ball_self hr₁)
    rw [norm_zero, mul_zero] at h1
    exact norm_le_zero_iff.mp h1
  refine ⟨fun p => Lg (W p), r₂ / 2, 1 + ∑ i ∈ Finset.range 9, K i, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [Finset.sum_nonneg hK0]
  · exact hcomp.mono (Metric.ball_subset_ball (by linarith))
  · intro p hp i hi
    have h1 := hK i (Finset.mem_range.mpr (by omega)) p (Metric.ball_subset_closedBall hp)
    have h2 := Finset.single_le_sum hK0 (Finset.mem_range.mpr (by omega : i < 9))
    linarith
  · intro b; simp only [hW0, hLg0]
  · intro p hp
    dsimp only
    rw [(hin p (Metric.ball_subset_ball (by linarith) hp)).2, inv_mul_cancel_right]

section Lip

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- **The exponential is Lipschitz near zero**, in the chord metric. -/
theorem vacl_exp_lip (hT : IsLieFrame M T) : ∃ C : ℝ, 1 ≤ C ∧ ∀ a b : Fin M.dim → ℝ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
    M.chordDist (expG M T a) (expG M T b) ≤ C * ‖a - b‖ := by
  let F : (Fin M.dim → ℝ) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun y => NormedSpace.exp (lieL T y)
  have hF : ContDiff ℝ 1 F := ((Extract.contDiff_expMat.of_le le_top).comp (lieL T).contDiff)
  -- the Frobenius norm is bounded by a multiple of the norm of the entries
  have hent : ∀ (i j : Fin M.repDim), ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : Fin M.dim → ℝ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      ‖F a i j - F b i j‖ ≤ C * ‖a - b‖ := by
    intro i j
    let E : Matrix (Fin M.repDim) (Fin M.repDim) ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun A => A i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hG : ContDiff ℝ 1 fun y => E (F y) := E.contDiff.comp hF
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin M.dim → ℝ) 1).exists_bound_of_continuousOn
      (hG.continuous_fderiv one_ne_zero).continuousOn
    refine ⟨max C 0, le_max_right _ _, fun a b ha hb => ?_⟩
    exact (convex_closedBall (0 : Fin M.dim → ℝ) 1).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fun y => E (F y)) (fun x _ => (hG.differentiable one_ne_zero) x)
      (fun x hx => (hC x hx).trans (le_max_left _ _)) (mem_closedBall_zero_iff.mpr hb) (mem_closedBall_zero_iff.mpr ha)
  choose C hC0 hC using hent
  set S : ℝ := ∑ i, ∑ j, C i j with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC0 i j
  refine ⟨1 + S, by linarith, fun a b ha hb => ?_⟩
  have h1 : M.chordDist (expG M T a) (expG M T b) ^ 2 ≤ (S * ‖a - b‖) ^ 2 := by
    rw [chordDist_sq_def, hT.rho_expG, hT.rho_expG, frobNormSq_eq_sum_normSq]
    have h2 : ∀ i j, Complex.normSq ((F a - F b) i j) ≤ (C i j * ‖a - b‖) ^ 2 := fun i j => by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC i j a b ha hb) 2
    have h3 : ∑ j, ∑ i, Complex.normSq ((F a - F b) i j) ≤ (∑ j, ∑ i, C i j * ‖a - b‖) ^ 2 := by
      have h4 : ∀ (s : Finset (Fin M.repDim × Fin M.repDim)) (g : Fin M.repDim × Fin M.repDim → ℝ), (∀ p, 0 ≤ g p) →
          ∑ p ∈ s, g p ^ 2 ≤ (∑ p ∈ s, g p) ^ 2 := fun s g hg => Finset.sum_sq_le_sq_sum_of_nonneg fun p _ => hg p
      have h5 := h4 Finset.univ (fun p => C p.2 p.1 * ‖a - b‖) fun p => mul_nonneg (hC0 _ _) (norm_nonneg _)
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h5
      exact (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => h2 i j).trans h5
    have h6 : ∑ j, ∑ i, C i j * ‖a - b‖ = S * ‖a - b‖ := by
      rw [hS, Finset.sum_comm]
      simp only [Finset.sum_mul]
    rw [h6] at h3
    refine le_trans (le_of_eq ?_) h3
    rfl
  have h2 := abs_le_of_sq_le_sq h1 (mul_nonneg hS0 (norm_nonneg _))
  rw [abs_of_nonneg (Extract.chord_nonneg M _ _)] at h2
  refine h2.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

end Lip

/-! ### 2. Many directions -/

/-- **Derivatives in many directions** from derivatives in at most eight coordinate directions. -/
theorem vacl_many_dirs {N : ℕ} {G : (Fin N → ℝ) → ℝ} (hG : ContDiffAt ℝ 8 G 0) {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ k : ℕ, k ≤ 8 → ∀ i : Fin k → Fin N,
      ‖iteratedFDeriv ℝ k (fun θ : Fin k → ℝ => G fun j => ∑ l, θ l * if i l = j then 1 else 0) 0‖ ≤ κ)
    {k : ℕ} (hk : k ≤ 8) : ‖iteratedFDeriv ℝ k G 0‖ ≤ (N : ℝ) ^ k * κ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  have hm : m = fun l => ∑ j : Fin N, m l j • (Pi.single j (1 : ℝ) : Fin N → ℝ) := by
    funext l; exact pi_eq_sum_univ' (m l)
  have h1 := (iteratedFDeriv ℝ k G 0).toMultilinearMap.map_sum
    (fun (l : Fin k) (j : Fin N) => m l j • (Pi.single j (1 : ℝ) : Fin N → ℝ))
  have h2 : iteratedFDeriv ℝ k G 0 m = ∑ i : Fin k → Fin N, (∏ l, m l (i l)) *
      iteratedFDeriv ℝ k G 0 fun l => (Pi.single (i l) (1 : ℝ) : Fin N → ℝ) := by
    conv_lhs => rw [hm]
    refine Eq.trans h1 (Finset.sum_congr rfl fun i _ => ?_)
    have h3 := (iteratedFDeriv ℝ k G 0).toMultilinearMap.map_smul_univ (fun l => m l (i l))
      fun l => (Pi.single (i l) (1 : ℝ) : Fin N → ℝ)
    exact h3
  have h4 : ∀ i : Fin k → Fin N, |iteratedFDeriv ℝ k G 0 fun l => (Pi.single (i l) (1 : ℝ) : Fin N → ℝ)| ≤ κ := by
    intro i
    let J : (Fin k → ℝ) →L[ℝ] (Fin N → ℝ) := LinearMap.toContinuousLinearMap
      { toFun := fun θ j => ∑ l, θ l * if i l = j then 1 else 0
        map_add' := fun θ θ' => by
          funext j; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c θ => by
          funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
    have hJ : ∀ l, J (Pi.single l 1) = Pi.single (i l) 1 := fun l => by
      funext j
      change ∑ l', (Pi.single l (1 : ℝ) : Fin k → ℝ) l' * (if i l' = j then 1 else 0) = _
      rw [Finset.sum_eq_single l (fun l' _ hl => by rw [Pi.single_eq_of_ne hl, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_mul, Pi.single_apply]
      exact if_congr eq_comm rfl rfl
    have hG0 : ContDiffAt ℝ 8 G (J 0) := by rw [map_zero]; exact hG
    have h5 := iteratedFDeriv_comp_linear_at J hG0 hk
    rw [map_zero] at h5
    have h6 := h k hk i
    change ‖iteratedFDeriv ℝ k (G ∘ J) 0‖ ≤ κ at h6
    have h7 := (iteratedFDeriv ℝ k (G ∘ J) 0).le_opNorm fun l => Pi.single l 1
    rw [Finset.prod_eq_one fun l _ => by rw [Pi.norm_single, norm_one], mul_one] at h7
    rw [h5] at h7
    have h8 : ((iteratedFDeriv ℝ k G 0).compContinuousLinearMap fun _ => J) (fun l => Pi.single l 1) =
        iteratedFDeriv ℝ k G 0 fun l => (Pi.single (i l) (1 : ℝ) : Fin N → ℝ) := by
      rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
      exact congrArg _ (funext hJ)
    rw [h8, ← h5] at h7
    exact h7.trans h6
  rw [h2, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _i : Fin k → Fin N, (∏ l, ‖m l‖) * κ := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, Finset.abs_prod]
        exact mul_le_mul (prod_le_prod_nonneg _ (fun _ _ => abs_nonneg _) fun l _ => norm_le_pi_norm (m l) (i l)) (h4 i)
          (abs_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-! ### 3. The normalized angles -/

/-- **From moved spins to angles.** `x` lists the sites whose spins are `exp(g y)`. All sizes are explicit. -/
theorem vacl_angle_jet (hT : IsLieFrame M T) : ∃ r C : ℝ, 0 < r ∧ 1 ≤ C ∧
    ∀ {S X : Type} [Fintype X] (site : X → S), Function.Injective site → ∀ (A : Finset S), (∀ s ∈ A, ∃ x, site x = s) →
    ∀ (f : (S → M.G) → ℝ), DependsOnSites A f → ∀ {g t κ : ℝ}, 0 < g → g ≤ 1 → g ≤ t → 0 ≤ κ →
    ∀ (cfg : (X → Fin M.dim → ℝ) → S → M.G), (∀ y x, cfg y (site x) = expG M T fun a => g * y x a) →
    ∀ y₀ : X → Fin M.dim → ℝ, g * ‖y₀‖ < r →
    (∀ (k : ℕ) (v : Fin k → S → Fin M.dim → ℝ), (∀ j, ∀ s ∈ A, ∑ a, v j s a ^ 2 ≤ t ^ 2) →
      ContDiffAt ℝ 8 (fun θ : Fin k → ℝ => f (moveCfg M T v θ (cfg y₀))) 0 ∧
      (k ≤ 8 → ∀ j ≤ 8, ‖iteratedFDeriv ℝ j (fun θ : Fin k → ℝ => f (moveCfg M T v θ (cfg y₀))) 0‖ ≤ κ)) →
    ContDiffAt ℝ 8 (fun y => f (cfg y)) y₀ ∧ ∀ k ≤ 8, ‖iteratedFDeriv ℝ k (fun y => f (cfg y)) y₀‖ ≤
      40320 * C ^ 8 * (((Fintype.card X * M.dim : ℕ) : ℝ) + 1) ^ 8 * κ := by
  obtain ⟨Lam, r, C, hr, hC, hLc, hLd, hL0, hLe⟩ := vacl_ratio_chart hT
  refine ⟨r, C, hr, hC, ?_⟩
  intro S X _ site hsite A hA f hf g t κ hg hg1 hgt hκ cfg hcfg y₀ hy₀ hmove
  have ht : 0 < t := lt_of_lt_of_le hg hgt
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = Fintype.card X * M.dim := ⟨_, rfl⟩
  have hcard : Fintype.card (X × Fin M.dim) = N := by rw [Fintype.card_prod, Fintype.card_fin, hN]
  let ε : Fin N ≃ X × Fin M.dim := (Fintype.equivFinOfCardEq hcard).symm
  -- the coordinate directions
  let v : Fin N → S → Fin M.dim → ℝ := fun k s a => if site (ε k).1 = s ∧ (ε k).2 = a then t else 0
  have hv : ∀ k s, ∑ a, v k s a ^ 2 ≤ t ^ 2 := fun k s => by
    by_cases h1 : site (ε k).1 = s
    · simp only [v, h1, true_and]
      rw [Finset.sum_eq_single (ε k).2 (fun a _ ha => by rw [ite_eq_right ha.symm]; ring)
        (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
    · simp only [v, h1, false_and, ite_false]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
      positivity
  let G : (Fin N → ℝ) → ℝ := fun θ => f (moveCfg M T v θ (cfg y₀))
  have hG : ContDiffAt ℝ 8 G 0 := (hmove N v fun k s _ => hv k s).1
  have hGb : ∀ k ≤ 8, ‖iteratedFDeriv ℝ k G 0‖ ≤ (N : ℝ) ^ k * κ := fun k hk => by
    refine vacl_many_dirs hG hκ (fun k hk i => ?_) hk
    have h1 := (hmove k (fun l s a => ∑ j, (if i l = j then 1 else 0) * v j s a) fun l s _ => ?_).2 hk k hk
    · have h2 : (fun θ : Fin k → ℝ => G fun j => ∑ l, θ l * if i l = j then 1 else 0) =
          fun θ => f (moveCfg M T (fun l s a => ∑ j, (if i l = j then 1 else 0) * v j s a) θ (cfg y₀)) := by
        funext θ
        exact congrArg f (moveCfg_linear v (fun l j => if i l = j then 1 else 0) θ (cfg y₀))
      rw [h2]; exact h1
    · have h2 : ∀ a, ∑ j, (if i l = j then (1 : ℝ) else 0) * v j s a = v (i l) s a := fun a => by
        simp
      simp only [h2]; exact hv _ s
  -- the parameters as functions of the angles
  let P : X → (X → Fin M.dim → ℝ) → (Fin M.dim → ℝ) × (Fin M.dim → ℝ) := fun x y => (g • y x, g • y₀ x)
  let Θ : (X → Fin M.dim → ℝ) → Fin N → ℝ := fun y k => t⁻¹ * Lam (P (ε k).1 y) (ε k).2
  have hP0 : ∀ x, P x y₀ ∈ Metric.ball (0 : (Fin M.dim → ℝ) × (Fin M.dim → ℝ)) r := fun x => by
    rw [mem_ball_zero_iff]
    have h1 : ‖g • y₀ x‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg hg.le]
      exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm y₀ x) hg.le).trans_lt hy₀
    exact max_lt h1 h1
  have hPc : ∀ x, Continuous (P x) := fun x => by
    refine Continuous.prodMk ?_ continuous_const
    exact (continuous_apply x).const_smul g
  let Q : X → (X → Fin M.dim → ℝ) →L[ℝ] (Fin M.dim → ℝ) × (Fin M.dim → ℝ) := fun x =>
    (ContinuousLinearMap.inl ℝ (Fin M.dim → ℝ) (Fin M.dim → ℝ)).comp (g • ContinuousLinearMap.proj x)
  have hQ : ∀ x, ‖Q x‖ ≤ g := fun x => by
    refine ContinuousLinearMap.opNorm_le_bound _ hg.le fun y => ?_
    change ‖((g • y x, 0) : (Fin M.dim → ℝ) × (Fin M.dim → ℝ))‖ ≤ _
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), norm_smul, Real.norm_of_nonneg hg.le]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm y x) hg.le
  have hPQ : ∀ x y, P x y = (0, g • y₀ x) + Q x y := fun x y => by
    change (g • y x, g • y₀ x) = (0, g • y₀ x) + (g • y x, 0)
    simp
  -- derivatives of the parameters
  have hLat : ∀ x, ContDiffAt ℝ 8 Lam (P x y₀) := fun x => hLc.contDiffAt (Metric.isOpen_ball.mem_nhds (hP0 x))
  have hcomp : ∀ x, ContDiffAt ℝ 8 (fun y => Lam (P x y)) y₀ ∧
      ∀ i ≤ 8, ‖iteratedFDeriv ℝ i (fun y => Lam (P x y)) y₀‖ ≤ C * g ^ i := by
    intro x
    let Ls : (Fin M.dim → ℝ) × (Fin M.dim → ℝ) → Fin M.dim → ℝ := fun p => Lam ((0, g • y₀ x) + p)
    have h1 : (fun y => Lam (P x y)) = Ls ∘ Q x := by
      funext y; exact congrArg Lam (hPQ x y)
    have h2 : ContDiffAt ℝ 8 Ls (Q x y₀) := by
      refine ContDiffAt.comp (Q x y₀) (g := Lam) ?_ (contDiff_const.add contDiff_id).contDiffAt
      rw [← hPQ]; exact hLat x
    rw [h1]
    refine ⟨h2.comp y₀ (Q x).contDiff.contDiffAt, fun i hi => ?_⟩
    refine (norm_iteratedFDeriv_linear_le (Q x) h2 hi).trans ?_
    have h3 := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := Lam) i ((0, g • y₀ x) : (Fin M.dim → ℝ) × (Fin M.dim → ℝ))
      (Q x y₀)
    rw [h3, ← hPQ]
    exact mul_le_mul (hLd _ (hP0 x) i hi) (pow_le_pow_left₀ (norm_nonneg _) (hQ x) i) (by positivity) (by linarith)
  have hΘk : ∀ k, ContDiffAt ℝ 8 (fun y => Θ y k) y₀ := fun k =>
    contDiffAt_const.mul (contDiffAt_pi.mp (hcomp (ε k).1).1 (ε k).2)
  have hΘc : ContDiffAt ℝ 8 Θ y₀ := contDiffAt_pi.mpr hΘk
  have hΘb : ∀ i : ℕ, 1 ≤ i → i ≤ 8 → ‖iteratedFDeriv ℝ i Θ y₀‖ ≤ C ^ i := by
    intro i hi1 hi
    have hi' : ((i : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hi
    refine norm_iteratedFDeriv_pi_le hΘc hi (by positivity) fun k => ?_
    let R : (Fin M.dim → ℝ) →L[ℝ] ℝ := t⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M.dim => ℝ) (ε k).2
    have hR : ‖R‖ ≤ t⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
      change ‖t⁻¹ * z (ε k).2‖ ≤ _
      rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ t⁻¹)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z _) (by positivity)
    have h1 := R.iteratedFDeriv_comp_left (hcomp (ε k).1).1 hi'
    have h2 : (fun y => Θ y k) = R ∘ fun y => Lam (P (ε k).1 y) := rfl
    rw [h2, h1]
    refine (R.norm_compContinuousMultilinearMap_le _).trans ?_
    calc ‖R‖ * ‖iteratedFDeriv ℝ i (fun y => Lam (P (ε k).1 y)) y₀‖ ≤ t⁻¹ * (C * g ^ i) :=
          mul_le_mul hR ((hcomp (ε k).1).2 i hi) (norm_nonneg _) (by positivity)
      _ ≤ t⁻¹ * (C * t) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by linarith)) (by positivity)
          calc g ^ i ≤ g ^ 1 := pow_le_pow_of_le_one hg.le hg1 hi1
            _ = g := pow_one g
            _ ≤ t := hgt
      _ = C := by field_simp
      _ ≤ C ^ i := le_self_pow₀ hC (by omega)
  have hΘ0 : Θ y₀ = 0 := by
    funext k
    change t⁻¹ * Lam (g • y₀ (ε k).1, g • y₀ (ε k).1) (ε k).2 = 0
    rw [hL0]; simp
  -- the function in the angles
  have heq : (fun y => f (cfg y)) =ᶠ[𝓝 y₀] G ∘ Θ := by
    have h1 : ∀ᶠ y in 𝓝 y₀, ∀ x, P x y ∈ Metric.ball (0 : (Fin M.dim → ℝ) × (Fin M.dim → ℝ)) r :=
      eventually_all.mpr fun x => (hPc x).continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds (hP0 x))
    filter_upwards [h1] with y hy
    refine hf _ _ fun s hs => ?_
    obtain ⟨x, rfl⟩ := hA s hs
    have h2 := hLe _ (hy x)
    have h3 : (fun a => ∑ k, Θ y k * v k (site x) a) = Lam (P x y) := by
      funext a
      rw [← ε.symm.sum_comp, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single a]
        · simp only [Θ, v, Equiv.apply_symm_apply, and_self, ite_true]
          field_simp
        · intro a' _ ha
          simp only [v, Equiv.apply_symm_apply, ha, and_false, ite_false, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x' _ hx
        refine Finset.sum_eq_zero fun a' _ => ?_
        have h4 : site x' ≠ site x := fun h => hx (hsite h)
        simp only [v, Equiv.apply_symm_apply, h4, false_and, ite_false, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    change cfg y (site x) = expG M T (fun a => ∑ k, Θ y k * v k (site x) a) * cfg y₀ (site x)
    rw [h3, hcfg, hcfg]
    exact h2.symm
  have hG0 : ContDiffAt ℝ 8 G (Θ y₀) := by rw [hΘ0]; exact hG
  refine ⟨(hG0.comp y₀ hΘc).congr_of_eventuallyEq heq, fun k hk => ?_⟩
  rw [(heq.iteratedFDeriv ℝ k).eq_of_nhds]
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine (norm_iteratedFDeriv_comp_at hk hG0 hΘc (C := ((N : ℝ) + 1) ^ 8 * κ) (D := C) (fun i hi => ?_)
    fun i hi1 hi => hΘb i hi1 (hi.trans hk)).trans ?_
  · rw [hΘ0]
    refine (hGb i (hi.trans hk)).trans (mul_le_mul_of_nonneg_right ?_ hκ)
    calc (N : ℝ) ^ i ≤ ((N : ℝ) + 1) ^ i := pow_le_pow_left₀ hN0 (by linarith) i
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (hi.trans hk)
  · have h1 : ((k.factorial : ℕ) : ℝ) ≤ 40320 := by exact_mod_cast (Nat.factorial_le hk).trans (le_of_eq (by decide))
    have h2 : C ^ k ≤ C ^ 8 := pow_le_pow_right₀ hC hk
    rw [← hN]
    calc _ ≤ 40320 * (((N : ℝ) + 1) ^ 8 * κ) * C ^ 8 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h2 (by positivity) (by positivity)
      _ = _ := by ring

end PCMMassGap
