-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeC8Curve30B
public import PCMMassGap.Proofs.SectionThreeGasData30B
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Matrix.Normed
import Mathlib

/-!
# Section 3: the logarithm along a curve of group elements

`C8Bound.along` needs a family of spins in the form `exp(y θ) q`. The fine spins of the integrated step have the form
`exp(ξ θ) exp(w θ) V`, where `ξ` is the angle and `w` moves the output spin.

* `LieChart.exists_smooth_log`: near `1` the chart is a smooth function of the matrix.
* `exists_log_curve`: `exp(ξ θ) exp(w θ) = exp(y θ) exp(ξ θ₀)` near `θ₀`, with `y θ₀ = 0`. If the derivatives of order
  `i` of `ξ` and `w` are at most `D ^ i * s`, then those of `y` are at most `(C D) ^ i * s`, with `C` depending on the
  group only.
-/

@[expose] public section

namespace PCMMassGap

namespace LogCurve

open scoped BigOperators Matrix ContDiff Topology
open Classical Filter

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The matrix algebra of the representation. -/
abbrev Mat (M : PCMGroupRep) : Type := Matrix (Fin M.repDim) (Fin M.repDim) ℂ

/-- Element of the Lie algebra with coordinates `y`, as a continuous linear map. -/
noncomputable def lieL (T : Fin M.dim → Mat M) : (Fin M.dim → ℝ) →L[ℝ] Mat M :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => ∑ a, (y a : ℂ) • T a
      map_add' := fun x y => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by rw [Pi.add_apply, Complex.ofReal_add, add_smul]
      map_smul' := fun c x => by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun a _ => by
          rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul]; rfl }

lemma lieL_apply (y : Fin M.dim → ℝ) : lieL T y = ∑ a, (y a : ℂ) • T a := rfl

/-- Coordinates of a matrix in the frame, as a continuous linear map. -/
noncomputable def coordL (T : Fin M.dim → Mat M) : Mat M →L[ℝ] (Fin M.dim → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X a => frobInner (T a) X
      map_add' := fun X Y => by
        funext a
        simp only [frobInner, Matrix.mul_add, Matrix.trace_add, Complex.add_re, Pi.add_apply]
      map_smul' := fun c X => by
        funext a
        simp only [frobInner, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul,
          Complex.re_ofReal_mul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }

lemma coordL_apply (X : Mat M) (a : Fin M.dim) : coordL T X a = frobInner (T a) X := rfl

lemma coord_lie (hT : IsLieFrame M T) (y : Fin M.dim → ℝ) : coordL T (lieL T y) = y := by
  rw [lieL_apply, map_sum]
  funext b
  rw [Finset.sum_apply, Finset.sum_eq_single b]
  · rw [show ((y b : ℂ) • T b : Mat M) = (y b : ℝ) • T b from Complex.coe_smul (y b) (T b), map_smul, Pi.smul_apply,
      coordL_apply, hT.orth, ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro a _ hab
    rw [show ((y a : ℂ) • T a : Mat M) = (y a : ℝ) • T a from Complex.coe_smul (y a) (T a), map_smul, Pi.smul_apply,
      coordL_apply, hT.orth, ite_eq_right (Ne.symm hab), smul_eq_mul, mul_zero]
  · exact fun h => absurd (Finset.mem_univ b) h

lemma contDiff_expMat : ContDiff ℝ ω (fun X : Mat M => NormedSpace.exp X) :=
  AnalyticOnNhd.contDiff fun x _ => NormedSpace.exp_analytic x

lemma rho_expG (hT : IsLieFrame M T) (y : Fin M.dim → ℝ) :
    M.ρ (expG M T y) = NormedSpace.exp (lieL T y) := hT.rho_expG y

/-- Coordinates of `exp y - 1`. -/
noncomputable def expCoord (T : Fin M.dim → Mat M) (y : Fin M.dim → ℝ) : Fin M.dim → ℝ :=
  coordL T (NormedSpace.exp (lieL T y) - 1)

lemma contDiff_expCoord : ContDiff ℝ ω (expCoord T) :=
  (coordL T).contDiff.comp ((contDiff_expMat.comp (lieL T).contDiff).sub contDiff_const)

lemma hasFDerivAt_expCoord (hT : IsLieFrame M T) :
    HasFDerivAt (expCoord T) ((ContinuousLinearEquiv.refl ℝ (Fin M.dim → ℝ) :
      (Fin M.dim → ℝ) ≃L[ℝ] (Fin M.dim → ℝ)) : (Fin M.dim → ℝ) →L[ℝ] (Fin M.dim → ℝ)) 0 := by
  have h1 : HasFDerivAt (fun X : Mat M => NormedSpace.exp X) (1 : Mat M →L[ℝ] Mat M) (lieL T 0) := by
    rw [map_zero]; exact hasFDerivAt_exp_zero
  have h2 := (coordL T).hasFDerivAt.comp (0 : Fin M.dim → ℝ)
    ((h1.comp (0 : Fin M.dim → ℝ) (lieL T).hasFDerivAt).sub_const (1 : Mat M))
  refine h2.congr_fderiv ?_
  ext1 y
  exact coord_lie hT y

/-- Near `1` the chart is a smooth function of the matrix. -/
theorem exists_smooth_log (hT : IsLieFrame M T) (ch : LieChart M T) :
    ∃ F : Mat M → (Fin M.dim → ℝ), ContDiffAt ℝ 8 F 1 ∧ ∀ᶠ g in 𝓝 (1 : M.G), ch.psi g = F (M.ρ g) := by
  have h8 : ContDiffAt ℝ 8 (expCoord T) 0 := (contDiff_expCoord.of_le le_top).contDiffAt
  have hd := hasFDerivAt_expCoord hT
  have h0 : expCoord T 0 = 0 := by unfold expCoord; rw [map_zero, NormedSpace.exp_zero, sub_self, map_zero]
  let F : Mat M → (Fin M.dim → ℝ) := fun X => h8.localInverse hd (by norm_num) (coordL T (X - 1))
  have hz : coordL T ((1 : Mat M) - 1) = 0 := by rw [sub_self, map_zero]
  refine ⟨F, ?_, ?_⟩
  · have h1 := h8.to_localInverse hd (by norm_num)
    have h2 : ContDiff ℝ 8 fun X : Mat M => coordL T (X - 1) :=
      (coordL T).contDiff.comp (contDiff_id.sub contDiff_const)
    have h3 : (fun X : Mat M => coordL T (X - 1)) 1 = expCoord T 0 := hz.trans h0.symm
    have h4 : ∀ x : Fin M.dim → ℝ, x = expCoord T 0 → ContDiffAt ℝ 8 (h8.localInverse hd (by norm_num)) x :=
      fun x hx => hx ▸ h1
    exact ContDiffAt.comp (1 : Mat M) (h4 _ h3) h2.contDiffAt
  · have hinv : ∀ᶠ y in 𝓝 (0 : Fin M.dim → ℝ), h8.localInverse hd (by norm_num) (expCoord T y) = y :=
      (h8.hasStrictFDerivAt' hd (by norm_num)).eventually_left_inverse
    have hpsi1 : ch.psi 1 = 0 := by
      have h1 := (ch.psi_exp 0 (Metric.mem_ball_self ch.r₀_pos)).2
      rwa [expG_zero] at h1
    have hc : Tendsto ch.psi (𝓝 1) (𝓝 0) := by
      have h1 := ch.psi_cont.continuousAt (ch.W₀_open.mem_nhds ch.one_mem)
      rwa [ContinuousAt, hpsi1] at h1
    filter_upwards [hc.eventually hinv, ch.W₀_open.mem_nhds ch.one_mem] with g h1 h2
    have h3 : M.ρ g = NormedSpace.exp (lieL T (ch.psi g)) := by
      rw [← rho_expG hT, (ch.exp_psi g h2).2]
    change ch.psi g = h8.localInverse hd _ (coordL T (M.ρ g - 1))
    rw [h3]
    exact h1.symm

/-- Three coordinate vectors. -/
abbrev Three (M : PCMGroupRep) : Type := (Fin M.dim → ℝ) × (Fin M.dim → ℝ) × (Fin M.dim → ℝ)

/-- The coordinates of `exp ξ exp w exp(-ζ)`. -/
noncomputable def logThree (ch : LieChart M T) (p : Three M) : EuclideanSpace ℝ (Fin M.dim) :=
  WithLp.toLp 2 (ch.psi (expG M T p.1 * expG M T p.2.1 * (expG M T p.2.2)⁻¹))

lemma logThree_diag (ch : LieChart M T) (ζ : Fin M.dim → ℝ) : logThree ch (ζ, 0, ζ) = 0 := by
  have h1 := (ch.psi_exp 0 (Metric.mem_ball_self ch.r₀_pos)).2
  rw [expG_zero] at h1
  unfold logThree
  simp only [expG_zero, mul_one, mul_inv_cancel, h1]
  rfl

lemma rho_inv_expG (hT : IsLieFrame M T) (y : Fin M.dim → ℝ) :
    M.ρ (expG M T y)⁻¹ = NormedSpace.exp (lieL T (-y)) := by
  have h3 : NormedSpace.exp (lieL T (-y)) * NormedSpace.exp (lieL T y) = 1 := by
    rw [map_neg, ← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl (lieL T y))), neg_add_cancel,
      NormedSpace.exp_zero]
  rw [← rho_expG hT, ← rho_expG hT, ← map_mul] at h3
  have h4 : (expG M T y)⁻¹ = expG M T (-y) :=
    (eq_inv_of_mul_eq_one_left (M.ρ_faithful (h3.trans (map_one M.ρ).symm))).symm
  rw [h4, rho_expG hT]

/-- Near `0` the function `logThree` is smooth and is a logarithm. -/
lemma exists_ball_logThree (hT : IsLieFrame M T) (ch : LieChart M T) :
    ∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ 8 (logThree ch) (Metric.ball (0 : Three M) r) ∧
      ∀ p ∈ Metric.ball (0 : Three M) r, expG M T (logThree ch p) =
        expG M T p.1 * expG M T p.2.1 * (expG M T p.2.2)⁻¹ := by
  obtain ⟨F, hF, hFe⟩ := exists_smooth_log hT ch
  let γ : Three M → M.G := fun p => expG M T p.1 * expG M T p.2.1 * (expG M T p.2.2)⁻¹
  have hγc : Continuous γ :=
    ((ch.exp_cont.comp continuous_fst).mul (ch.exp_cont.comp (continuous_fst.comp continuous_snd))).mul
      (ch.exp_cont.comp (continuous_snd.comp continuous_snd)).inv
  have hγ0 : γ 0 = 1 := by simp only [γ, Prod.fst_zero, Prod.snd_zero, expG_zero, mul_one, inv_one]
  let mat : Three M → Mat M := fun p =>
    NormedSpace.exp (lieL T p.1) * NormedSpace.exp (lieL T p.2.1) * NormedSpace.exp (lieL T (-p.2.2))
  have hmat : ContDiff ℝ 8 mat := by
    have h1 : ContDiff ℝ 8 fun X : Mat M => NormedSpace.exp X := contDiff_expMat.of_le le_top
    exact ((h1.comp ((lieL T).contDiff.comp contDiff_fst)).mul
      (h1.comp ((lieL T).contDiff.comp (contDiff_fst.comp contDiff_snd)))).mul
        (h1.comp ((lieL T).contDiff.comp (contDiff_snd.comp contDiff_snd).neg))
  have hmatγ : ∀ p, M.ρ (γ p) = mat p := fun p => by
    simp only [γ, mat, map_mul, rho_expG hT, rho_inv_expG hT]
  have hmat0 : mat 0 = 1 := by rw [← hmatγ, hγ0, map_one]
  let L : (Fin M.dim → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin M.dim) :=
    ((EuclideanSpace.equiv (Fin M.dim) ℝ).symm : (Fin M.dim → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin M.dim))
  have hev : ∀ᶠ p in 𝓝 (0 : Three M), logThree ch p = L (F (mat p)) := by
    have h1 : Tendsto γ (𝓝 0) (𝓝 1) := by rw [← hγ0]; exact hγc.continuousAt
    filter_upwards [h1.eventually hFe] with p hp
    rw [← hmatγ, ← hp]; rfl
  have hsm : ContDiffAt ℝ 8 (logThree ch) 0 := by
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    refine L.contDiff.contDiffAt.comp (0 : Three M) (ContDiffAt.comp (0 : Three M) ?_ hmat.contDiffAt)
    rw [hmat0]; exact hF
  obtain ⟨U, hUo, hU0, hU⟩ := exists_isOpen_contDiffOn hsm
  have hW : γ ⁻¹' ch.W₀ ∈ 𝓝 (0 : Three M) :=
    hγc.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact ch.W₀_open.mem_nhds ch.one_mem)
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hUo.mem_nhds hU0) hW)
  exact ⟨r, hr, hU.mono fun p hp => (hrU hp).1, fun p hp => (ch.exp_psi _ (hrU hp).2).2⟩

/-- **The logarithm along a curve.** -/
theorem exists_log_curve (hT : IsLieFrame M T) :
    ∃ r₁ C : ℝ, 0 < r₁ ∧ 1 ≤ C ∧ ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (θ₀ : E)
      (ξ w : E → Fin M.dim → ℝ), ContDiffAt ℝ 8 ξ θ₀ → ContDiffAt ℝ 8 w θ₀ → ‖ξ θ₀‖ ≤ r₁ → w θ₀ = 0 →
      ∀ D s : ℝ, 0 ≤ D → 0 < s → s ≤ 1 →
      (∀ i : ℕ, 1 ≤ i → i ≤ 8 → ‖iteratedFDeriv ℝ i ξ θ₀‖ ≤ D ^ i * s) →
      (∀ i : ℕ, 1 ≤ i → i ≤ 8 → ‖iteratedFDeriv ℝ i w θ₀‖ ≤ D ^ i * s) →
      ∃ y : E → EuclideanSpace ℝ (Fin M.dim), ContDiffAt ℝ 8 y θ₀ ∧ y θ₀ = 0 ∧
        (∀ᶠ θ in 𝓝 θ₀, expG M T (ξ θ) * expG M T (w θ) = expG M T (y θ) * expG M T (ξ θ₀)) ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ 8 → ‖iteratedFDeriv ℝ i y θ₀‖ ≤ (C * D) ^ i * s := by
  obtain ⟨ch⟩ := exists_lieChart hT
  obtain ⟨r, hr, hsm, hlog⟩ := exists_ball_logThree hT ch
  -- a common bound of the derivatives on the diagonal
  let diag : (Fin M.dim → ℝ) → Three M := fun ζ => (ζ, 0, ζ)
  have hdiag : Continuous diag := continuous_id.prodMk (continuous_const.prodMk continuous_id)
  have hdn : ∀ ζ, ‖diag ζ‖ = ‖ζ‖ := fun ζ => by
    simp only [diag, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg ζ), max_self]
  have hin : ∀ ζ ∈ Metric.closedBall (0 : Fin M.dim → ℝ) (r / 2), diag ζ ∈ Metric.ball (0 : Three M) r := by
    intro ζ hζ
    rw [mem_ball_zero_iff, hdn]
    rw [mem_closedBall_zero_iff] at hζ
    linarith
  have hbd : ∀ k : ℕ, k ≤ 8 → ∃ B : ℝ, ∀ ζ ∈ Metric.closedBall (0 : Fin M.dim → ℝ) (r / 2),
      ‖iteratedFDeriv ℝ k (logThree ch) (diag ζ)‖ ≤ B := by
    intro k hk
    have h1 : ContinuousOn (iteratedFDerivWithin ℝ k (logThree ch) (Metric.ball (0 : Three M) r))
        (Metric.ball (0 : Three M) r) :=
      hsm.continuousOn_iteratedFDerivWithin (by exact_mod_cast hk) Metric.isOpen_ball.uniqueDiffOn
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Fin M.dim → ℝ) (r / 2)).exists_bound_of_continuousOn
      (h1.comp hdiag.continuousOn hin)
    refine ⟨B, fun ζ hζ => ?_⟩
    rw [← iteratedFDerivWithin_of_isOpen k Metric.isOpen_ball (hin ζ hζ)]
    exact hB ζ hζ
  choose! B hB using hbd
  let C₀ : ℝ := 1 + ∑ k ∈ Finset.range 9, |B k|
  have hC₀ : 1 ≤ C₀ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hBC : ∀ k ≤ 8, B k ≤ C₀ := fun k hk => by
    have h1 := Finset.single_le_sum (f := fun k => |B k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega : k < 9))
    have h2 := le_abs_self (B k)
    linarith
  have h8 : ∀ i ≤ 8, (i.factorial : ℝ) ≤ (8 : ℕ).factorial := fun i hi => by
    exact_mod_cast Nat.factorial_le hi
  have h81 : (1 : ℝ) ≤ (8 : ℕ).factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero 8)
  refine ⟨r / 2, (8 : ℕ).factorial * ((8 : ℕ).factorial * C₀), by positivity, ?_, ?_⟩
  · nlinarith [mul_le_mul h81 hC₀ zero_le_one (by positivity : (0 : ℝ) ≤ (8 : ℕ).factorial)]
  intro E _ _ θ₀ ξ w hξ hw hξ0 hw0 D s hD hs hs1 hξD hwD
  set ζ : Fin M.dim → ℝ := ξ θ₀ with hζ
  have hζb : ζ ∈ Metric.closedBall (0 : Fin M.dim → ℝ) (r / 2) := by rw [mem_closedBall_zero_iff]; exact hξ0
  -- the curve, scaled
  let ι : (Fin M.dim → ℝ) × (Fin M.dim → ℝ) →L[ℝ] Three M :=
    (ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.snd ℝ _ _).prod 0)
  have hι : ‖ι‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c => ?_
    rw [one_mul]
    change ‖((c.1, (c.2, 0)) : Three M)‖ ≤ ‖c‖
    simp only [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg c.2), le_refl]
  let a : (Fin M.dim → ℝ) × (Fin M.dim → ℝ) → Three M := fun c => (s • ι) c + (0, 0, ζ)
  let c : E → (Fin M.dim → ℝ) × (Fin M.dim → ℝ) := fun θ => (s⁻¹ • ξ θ, s⁻¹ • w θ)
  have hac : ∀ θ, a (c θ) = (ξ θ, w θ, ζ) := fun θ => by
    simp only [a, c, ι, _root_.smul_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', _root_.zero_apply, Prod.smul_mk,
      smul_smul, mul_inv_cancel₀ hs.ne', one_smul, smul_zero, Prod.mk_add_mk, add_zero, zero_add]
  have ha0 : a (c θ₀) = diag ζ := by rw [hac, hw0]
  have hca : ContDiff ℝ 8 a := (s • ι).contDiff.add contDiff_const
  have hcc : ContDiffAt ℝ 8 c θ₀ := (hξ.const_smul _).prodMk (hw.const_smul _)
  have hLat : ContDiffAt ℝ 8 (logThree ch) (a (c θ₀)) := by
    rw [ha0]; exact hsm.contDiffAt (Metric.isOpen_ball.mem_nhds (hin ζ hζb))
  -- derivatives of the affine map
  have haD : ∀ j : ℕ, 1 ≤ j → ‖iteratedFDeriv ℝ j a (c θ₀)‖ ≤ s ^ j := by
    intro j hj
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    have hfd : fderiv ℝ a = fun _ => s • ι := by
      funext x
      exact ((s • ι).hasFDerivAt.add_const ((0, 0, ζ) : Three M)).fderiv
    rw [← norm_iteratedFDeriv_fderiv, hfd]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [norm_iteratedFDeriv_zero, zero_add, pow_one, norm_smul, Real.norm_of_nonneg hs.le]
      exact mul_le_of_le_one_right hs.le hι
    · rw [iteratedFDeriv_const_of_ne hn.ne']
      simp only [Pi.zero_apply, norm_zero]
      positivity
  let G := logThree ch ∘ a
  have hGc : ContDiffAt ℝ 8 G (c θ₀) := hLat.comp _ hca.contDiffAt
  have hG0 : G (c θ₀) = 0 := by
    change logThree ch (a (c θ₀)) = 0
    rw [ha0]; exact logThree_diag ch ζ
  have hGD : ∀ k ≤ 8, ‖iteratedFDeriv ℝ k G (c θ₀)‖ ≤ (8 : ℕ).factorial * C₀ * s := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [norm_iteratedFDeriv_zero, hG0, norm_zero]; positivity
    · have h1 := norm_iteratedFDeriv_comp_le_at hLat hca.contDiffAt hk (C := C₀) (D := s)
        (fun j hj => by rw [ha0]; exact (hB j (hj.trans hk) ζ hζb).trans (hBC j (hj.trans hk)))
        fun j hj1 _ => haD j hj1
      refine h1.trans ?_
      have h2 : s ^ k ≤ s := by
        calc s ^ k ≤ s ^ 1 := pow_le_pow_of_le_one hs.le hs1 hk0
          _ = s := pow_one s
      exact mul_le_mul (mul_le_mul_of_nonneg_right (h8 k hk) (by linarith)) h2 (by positivity) (by positivity)
  -- derivatives of the scaled curve
  have hcD : ∀ j : ℕ, 1 ≤ j → j ≤ 8 → ‖iteratedFDeriv ℝ j c θ₀‖ ≤ D ^ j := by
    intro j hj1 hj8
    have hj8' : ((j : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hj8
    have hone : ∀ u : E → Fin M.dim → ℝ, ContDiffAt ℝ 8 u θ₀ → ‖iteratedFDeriv ℝ j u θ₀‖ ≤ D ^ j * s →
        ‖iteratedFDeriv ℝ j (s⁻¹ • u) θ₀‖ ≤ D ^ j := by
      intro u hu hb
      rw [iteratedFDeriv_const_smul_apply (hu.of_le hj8'), norm_smul, norm_inv, Real.norm_of_nonneg hs.le,
        inv_mul_le_iff₀ hs, mul_comm]
      exact hb
    refine ContinuousMultilinearMap.opNorm_le_bound (pow_nonneg hD j) fun m => ?_
    have h1 := (ContinuousLinearMap.fst ℝ (Fin M.dim → ℝ) (Fin M.dim → ℝ)).iteratedFDeriv_comp_left hcc hj8'
    have h2 := (ContinuousLinearMap.snd ℝ (Fin M.dim → ℝ) (Fin M.dim → ℝ)).iteratedFDeriv_comp_left hcc hj8'
    have h3 : (iteratedFDeriv ℝ j c θ₀ m).1 = iteratedFDeriv ℝ j (s⁻¹ • ξ) θ₀ m :=
      (congrFun (congrArg DFunLike.coe h1) m).symm
    have h4 : (iteratedFDeriv ℝ j c θ₀ m).2 = iteratedFDeriv ℝ j (s⁻¹ • w) θ₀ m :=
      (congrFun (congrArg DFunLike.coe h2) m).symm
    have hP : 0 ≤ ∏ i, ‖m i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    rw [Prod.norm_def, h3, h4]
    exact max_le
      ((ContinuousMultilinearMap.le_opNorm _ m).trans
        (mul_le_mul_of_nonneg_right (hone ξ hξ (hξD j hj1 hj8)) hP))
      ((ContinuousMultilinearMap.le_opNorm _ m).trans
        (mul_le_mul_of_nonneg_right (hone w hw (hwD j hj1 hj8)) hP))
  refine ⟨G ∘ c, hGc.comp θ₀ hcc, hG0, ?_, fun i hi1 hi8 => ?_⟩
  · have h1 : ∀ᶠ θ in 𝓝 θ₀, a (c θ) ∈ Metric.ball (0 : Three M) r := by
      have h2 : ContinuousAt (fun θ => a (c θ)) θ₀ := hca.continuous.continuousAt.comp hcc.continuousAt
      refine h2.eventually_mem (Metric.isOpen_ball.mem_nhds ?_)
      rw [ha0]; exact hin ζ hζb
    filter_upwards [h1] with θ hθ
    have h2 := hlog _ hθ
    change _ = expG M T (logThree ch (a (c θ))) * _
    rw [h2, hac]
    simp only [inv_mul_cancel_right]
  · have h1 := norm_iteratedFDeriv_comp_le_at hGc hcc hi8 (C := (8 : ℕ).factorial * C₀ * s) (D := D)
      (fun j hj => hGD j (hj.trans hi8)) fun j hj1 hj => hcD j hj1 (hj.trans hi8)
    refine h1.trans ?_
    set A : ℝ := (8 : ℕ).factorial * ((8 : ℕ).factorial * C₀) with hA
    have hA1 : 1 ≤ A := by
      nlinarith [mul_le_mul h81 hC₀ zero_le_one (by positivity : (0 : ℝ) ≤ (8 : ℕ).factorial)]
    have h2 : (i.factorial : ℝ) * ((8 : ℕ).factorial * C₀ * s) ≤ A * s := by
      rw [hA]
      have := mul_le_mul_of_nonneg_right (h8 i hi8) (by positivity : (0 : ℝ) ≤ (8 : ℕ).factorial * C₀ * s)
      linarith
    have h3 : A ≤ A ^ i := le_self_pow₀ hA1 (by omega)
    calc (i.factorial : ℝ) * ((8 : ℕ).factorial * C₀ * s) * D ^ i ≤ A * s * D ^ i :=
          mul_le_mul_of_nonneg_right h2 (pow_nonneg hD i)
      _ ≤ A ^ i * s * D ^ i := by gcongr
      _ = (A * D) ^ i * s := by rw [mul_pow A D i, mul_right_comm]

end LogCurve

end PCMMassGap
