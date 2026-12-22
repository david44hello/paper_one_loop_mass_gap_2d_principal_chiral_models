-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitAlphaBHaar30B
public import PCMMassGap.Proofs.SectionThreeOrbitListsIso30B
import Mathlib

/-!
# Section 3, the canonical orbit: `α_h`, the logarithm of a product of two small exponentials

`exp(g a) exp(g b) = exp(g y(g))` with `y(g) → a + b`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open Filter Asymptotics

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

section Deriv

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Coordinates of a product of two exponentials, to first order. -/
lemma alp_deriv_two (hT : IsLieFrame M T) (a b : Fin M.dim → ℝ) (i : Fin M.dim) :
    HasDerivAt (fun s : ℝ => frobInner (T i) (expMat T (s • a) * expMat T (s • b))) (a i + b i) 0 := by
  have h0 : ∀ (s : ℝ) (y : Fin M.dim → ℝ), expMat T (s • y) = NormedSpace.exp (s • lieElt T y) := fun s y => by
    unfold expMat
    congr 1
    unfold lieElt
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Complex.coe_smul, smul_smul]
    simp
  have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (lieElt T a) 0
  have h3 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (lieElt T b) 0
  have h4 := h2.mul h3
  have h5 := (LinearMap.toContinuousLinearMap (lst_pair (T i))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h4
  rw [zero_smul, zero_smul, NormedSpace.exp_zero, one_mul, one_mul, one_mul, mul_one] at h5
  have h6 : (fun s : ℝ => frobInner (T i) (expMat T (s • a) * expMat T (s • b))) =
      (LinearMap.toContinuousLinearMap (lst_pair (T i))) ∘
        ((fun s : ℝ => NormedSpace.exp (s • lieElt T a)) * fun s : ℝ => NormedSpace.exp (s • lieElt T b)) := by
    funext s
    rw [h0, h0]; rfl
  rw [h6]
  refine h5.congr_deriv ?_
  have e : ∀ v : Fin M.dim → ℝ, lst_pair (T i) (lieElt T v) = v i := fun v => congrFun (lst_co_lieElt hT v) i
  change lst_pair (T i) (lieElt T a + lieElt T b) = _
  rw [map_add, e, e]

end Deriv

/-- The coordinates of an exponential. -/
noncomputable def alpCoord (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (v : Fin M.dim → ℝ) (i : Fin M.dim) : ℝ :=
  frobInner (T i) (expMat T v)

open scoped Matrix.Norms.Operator in
lemma alp_coord_deriv (hT : IsLieFrame M T) :
    HasFDerivAt (alpCoord T) (ContinuousLinearMap.id ℝ (Fin M.dim → ℝ)) 0 := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (alpCoord T) := by
    refine contDiff_pi.mpr fun i => ?_
    have h0 : ContDiff ℝ (⊤ : ℕ∞) fun v : Fin M.dim → ℝ =>
        ((T i, expMat T v) : Matrix (Fin M.repDim) (Fin M.repDim) ℂ × Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :=
      contDiff_const.prodMk (contDiff_expMat T)
    have h9 := contDiff_frobInner.comp h0
    exact h9
  have h2 := (h1.differentiable (by simp) 0).hasFDerivAt
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun v => funext fun i => ?_)
  -- the derivative along a line
  have h3 : HasDerivAt (fun s : ℝ => s • v) v 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have h4 : HasFDerivAt (alpCoord T) (fderiv ℝ (alpCoord T) 0) ((0 : ℝ) • v) := by rw [zero_smul]; exact h2
  have h5 := hasDerivAt_pi.mp (h4.comp_hasDerivAt (0 : ℝ) h3) i
  have h6 := alp_deriv_two hT v 0 i
  have h7 : (fun s : ℝ => frobInner (T i) (expMat T (s • v) * expMat T (s • (0 : Fin M.dim → ℝ)))) =
      fun s : ℝ => alpCoord T (s • v) i := by
    funext s; rw [smul_zero, expMat_zero, mul_one]; rfl
  rw [h7] at h6
  have h8 := h5.unique h6
  simpa using h8

/-- **Logarithm of a product.** -/
lemma alp_log_prod (hT : IsLieFrame M T) (a b : Fin M.dim → ℝ) : ∃ y : ℝ → Fin M.dim → ℝ,
    (∀ᶠ g in 𝓝[>] (0 : ℝ), expG M T (fun i => g * y g i) = expG M T (fun i => g * a i) * expG M T fun i => g * b i) ∧
      Tendsto y (𝓝[>] 0) (𝓝 fun i => a i + b i) := by
  obtain ⟨c⟩ := alb_exists_chart hT
  let u : ℝ → M.G := fun g => expG M T (g • a) * expG M T (g • b)
  have hu : Continuous u := by
    have h1 : ∀ v : Fin M.dim → ℝ, Continuous fun g : ℝ => expG M T (g • v) := fun v =>
      c.exp_cont.comp (continuous_id.smul continuous_const)
    exact (h1 a).mul (h1 b)
  have hu0 : u 0 = 1 := by simp only [u, zero_smul, expG_zero, mul_one]
  have hball : (0 : Fin M.dim → ℝ) ∈ Metric.ball (0 : Fin M.dim → ℝ) c.r₀ := Metric.mem_ball_self c.r₀_pos
  have h1W : (1 : M.G) ∈ c.W₀ := by rw [← expG_zero M T]; exact (c.psi_exp 0 hball).1
  have hpsi1 : c.psi 1 = 0 := by
    have := (c.psi_exp 0 hball).2
    rwa [expG_zero] at this
  let z : ℝ → Fin M.dim → ℝ := fun g => c.psi (u g)
  have hev : ∀ᶠ g in 𝓝[>] (0 : ℝ), u g ∈ c.W₀ :=
    ((hu.tendsto 0).eventually (c.W₀_open.mem_nhds (by rw [hu0]; exact h1W))).filter_mono nhdsWithin_le_nhds
  have hz0 : Tendsto z (𝓝[>] 0) (𝓝 0) := by
    have h1 : ContinuousAt c.psi (u 0) := c.psi_cont.continuousAt (c.W₀_open.mem_nhds (by rw [hu0]; exact h1W))
    have h2 : Tendsto z (𝓝 0) (𝓝 (c.psi (u 0))) := h1.tendsto.comp (hu.tendsto 0)
    rw [hu0, hpsi1] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  -- coordinates of the product
  let ψ : ℝ → Fin M.dim → ℝ := fun g i => frobInner (T i) (expMat T (g • a) * expMat T (g • b))
  have hψ : HasDerivAt ψ (fun i => a i + b i) 0 := hasDerivAt_pi.mpr fun i => alp_deriv_two hT a b i
  have hψ0 : ψ 0 = alpCoord T 0 := by
    funext i; simp only [ψ, zero_smul, expMat_zero, mul_one]; unfold alpCoord; rw [expMat_zero]
  have hprod : ∀ᶠ g in 𝓝[>] (0 : ℝ), alpCoord T (z g) = ψ g := by
    filter_upwards [hev] with g hg
    have h1 := congrArg M.ρ (c.exp_psi (u g) hg).2
    have h2 : M.ρ (u g) = M.ρ (expG M T (g • a)) * M.ρ (expG M T (g • b)) := map_mul _ _ _
    rw [h2, hT.rho_expG_eq, hT.rho_expG_eq, hT.rho_expG_eq] at h1
    funext i
    change frobInner (T i) (expMat T (c.psi (u g))) = _
    rw [h1]
  -- first orders
  have hR : (fun g => alpCoord T (z g) - alpCoord T 0 - z g) =o[𝓝[>] 0] z := by
    have h1 := (alp_coord_deriv hT).isLittleO.comp_tendsto hz0
    simpa [Function.comp_def] using h1
  have hE : (fun g : ℝ => ψ g - alpCoord T 0 - g • fun i => a i + b i) =o[𝓝[>] 0] fun g : ℝ => g := by
    have h1 := (hasDerivAt_iff_isLittleO.mp hψ).mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rw [hψ0] at h1
    simpa using h1
  have hsum : (fun g => alpCoord T (z g) - alpCoord T 0) =O[𝓝[>] 0] fun g : ℝ => g := by
    have h2 : (fun g : ℝ => g • fun i => a i + b i) =O[𝓝[>] 0] fun g : ℝ => g :=
      IsBigO.of_bound ‖fun i => a i + b i‖ (Eventually.of_forall fun g => by rw [norm_smul, mul_comm])
    refine (hE.isBigO.add h2).congr' (hprod.mono fun g hg => ?_) EventuallyEq.rfl
    change ψ g - alpCoord T 0 - (g • fun i => a i + b i) + (g • fun i => a i + b i) = alpCoord T (z g) - alpCoord T 0
    rw [hg, sub_add_cancel]
  have hZO : z =O[𝓝[>] 0] fun g : ℝ => g := by
    refine (hR.right_isBigO_add.congr_right fun g => ?_).trans hsum
    change alpCoord T (z g) - alpCoord T 0 - z g + z g = _
    rw [sub_add_cancel]
  have hdiff : (fun g => z g - g • fun i => a i + b i) =o[𝓝[>] 0] fun g : ℝ => g := by
    refine (hE.sub (hR.trans_isBigO hZO)).congr' (hprod.mono fun g hg => ?_) EventuallyEq.rfl
    change ψ g - alpCoord T 0 - (g • fun i => a i + b i) - (alpCoord T (z g) - alpCoord T 0 - z g) = z g - g • fun i => a i + b i
    rw [hg]; abel
  refine ⟨fun g i => g⁻¹ * z g i, ?_, tendsto_pi_nhds.mpr fun i => ?_⟩
  · filter_upwards [hev, self_mem_nhdsWithin] with g hg hg0
    have hgne : g ≠ 0 := (Set.mem_Ioi.mp hg0).ne'
    have e : (fun i => g * (g⁻¹ * z g i)) = z g := funext fun i => by rw [← mul_assoc, mul_inv_cancel₀ hgne, one_mul]
    rw [e]; exact (c.exp_psi (u g) hg).2
  · have h1 : (fun g => z g i - g * (a i + b i)) =o[𝓝[>] 0] fun g : ℝ => g := isLittleO_pi.mp hdiff i
    have h3 : Tendsto (fun g => (z g i - g * (a i + b i)) / g + (a i + b i)) (𝓝[>] 0) (𝓝 (0 + (a i + b i))) :=
      h1.tendsto_div_nhds_zero.add tendsto_const_nhds
    rw [zero_add] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with g hg0
    have hgne : g ≠ 0 := (Set.mem_Ioi.mp hg0).ne'
    field_simp; ring

end PCMMassGap
