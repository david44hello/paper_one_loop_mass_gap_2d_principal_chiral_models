-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvVertexRows30B
import Mathlib

/-!
# Section 3, the gas of one step: the projected block mean in exponential coordinates

`v1.tex` lines 845-852 and 957-966. If the spins of a block are `exp(ξ_p) V`, the projected mean is `exp(φ) V`, where `φ`
differs from the average of the `ξ_p` by a term of second order.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology Matrix.Norms.Operator
open MeasureTheory Classical Filter

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-! ### 1. The projection as a function of the angles -/

/-- Real coordinates of a matrix, as a linear map. -/
noncomputable def matCoordL (N : ℕ) : EMat N →ₗ[ℝ] (MatIdx N → ℝ) where
  toFun := matCoord
  map_add' A B := by
    funext k
    change matCoord (A + B) k = matCoord A k + matCoord B k
    unfold matCoord; split_ifs
    · rw [Matrix.add_apply, Complex.add_im]
    · rw [Matrix.add_apply, Complex.add_re]
  map_smul' c A := by
    funext k
    change matCoord (c • A) k = c * matCoord A k
    unfold matCoord; split_ifs
    · rw [Matrix.smul_apply, Complex.smul_im]; rfl
    · rw [Matrix.smul_apply, Complex.smul_re]; rfl

/-- A group element is its own nearest point. -/
lemma envv_proj_rho {L : ℕ} (spec : GroupObsSpec M L) (g : M.G) : M.ρ (spec.proj (M.ρ g)) = M.ρ g := by
  have h2 : frobNormSq (M.ρ g - M.ρ g) = 0 := by simp [frobNormSq, frobInner]
  have h3 := spec.proj_nearest (M.ρ g) ⟨g, by rw [h2]; exact pow_pos spec.hδ_pos 2⟩ g
  rw [h2] at h3
  have h4 := le_antisymm h3 (frobNormSq_nonneg_oc _)
  have h5 : ∑ k, matCoord (M.ρ g - M.ρ (spec.proj (M.ρ g))) k ^ 2 = 0 := by
    rw [← frobNormSq_matOf, matOf_matCoord]; exact h4
  have h6 : matCoord (M.ρ g - M.ρ (spec.proj (M.ρ g))) = 0 := funext fun k =>
    pow_eq_zero_iff two_ne_zero |>.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).mp h5 k
      (Finset.mem_univ k))
  have h7 : M.ρ g - M.ρ (spec.proj (M.ρ g)) = 0 := by
    rw [← matOf_matCoord (M.ρ g - M.ρ (spec.proj (M.ρ g))), h6, matOf_zero]
  exact (sub_eq_zero.mp h7).symm

/-- **The projected mean of `exp(ξ_p)`.** It is `exp(φ)`, where `φ` is the mean of the `ξ_p` up to second order. The mean
lies in the tube. -/
theorem envv_mean_core (hT : IsLieFrame M T) {L : ℕ} (spec : GroupObsSpec M L) : ∃ r₁ C : ℝ, 0 < r₁ ∧ 1 ≤ C ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ξ : E → Fin L × Fin L → Fin M.dim → ℝ} {x : E} {D s : ℝ},
      0 ≤ D → 0 < s → s ≤ r₁ → (∀ p, EnvJet (fun θ => ξ θ p) x D s) →
      ∃ φ : E → Fin M.dim → ℝ, EnvJet φ x D (C * s) ∧
        EnvJet (fun θ => φ θ - ∑ p, spec.b_wt p • ξ θ p) x D (C * s ^ 2) ∧
        ∀ᶠ θ in 𝓝 x, frobNormSq (∑ p, spec.b_wt p • expMat T (ξ θ p) - 1) < spec.δ ^ 2 ∧
          M.ρ (spec.proj (∑ p, spec.b_wt p • expMat T (ξ θ p))) = expMat T (φ θ) := by
  obtain ⟨ψ, hψs, hψ0, hψ⟩ := exists_proj_chart M hT spec
  obtain ⟨ch⟩ := exists_lieChart hT
  let κ : EMat M.repDim →ₗ[ℝ] (MatIdx M.repDim → ℝ) := matCoordL M.repDim
  obtain ⟨-, -, hκs, -, -⟩ := envv_lin_const κ
  let X : (Fin M.dim → ℝ) → MatIdx M.repDim → ℝ := fun v => κ (expMat T v - 1)
  have hX0 : X 0 = 0 := by simp only [X, expMat_zero, sub_self, map_zero]
  have hXs : ContDiff ℝ 8 X := hκs.comp (expMat_contDiff8.sub contDiff_const)
  have hψ8 : ContDiffAt ℝ 8 ψ 0 := hψs.of_le envv_eight_le
  -- `ψ` inverts the chart on the group
  have hinv : ∀ᶠ v in 𝓝 (0 : Fin M.dim → ℝ), ψ (X v) = v := by
    have hXc : Tendsto X (𝓝 0) (𝓝 0) := by
      have := hXs.continuous.tendsto 0
      rwa [hX0] at this
    have hψc : Tendsto (fun v => ψ (X v)) (𝓝 0) (𝓝 0) := by
      have := hψ8.continuousAt.tendsto.comp hXc
      rwa [hψ0] at this
    filter_upwards [hXc.eventually hψ, hψc.eventually (Metric.ball_mem_nhds 0 ch.r₀_pos),
      Metric.ball_mem_nhds (0 : Fin M.dim → ℝ) ch.r₀_pos] with v h1 h2 h3
    have h4 : (1 : EMat M.repDim) + matOf (X v) = M.ρ (expG M T v) := by
      change 1 + matOf (matCoord (expMat T v - 1)) = _
      rw [matOf_matCoord, hT.rho_expG_eq]; abel
    have h5 := h1.1
    rw [h4, envv_proj_rho, ← hT.rho_expG_eq] at h5
    have h6 := M.ρ_faithful h5
    rw [← (ch.psi_exp _ h2).2, ← h6, (ch.psi_exp _ h3).2]
  have hψd := hψ8.differentiableAt (by norm_num)
  have hψ' : ∀ w, fderiv ℝ ψ 0 (κ (lieElt T w)) = w := by
    intro w
    have h1 : HasDerivAt (fun t : ℝ => X (t • w)) (κ (lieElt T w)) 0 :=
      envv_lin_deriv κ ((hasDerivAt_expMat T w).sub_const (1 : EMat M.repDim))
    have h2 : HasFDerivAt ψ (fderiv ℝ ψ 0) (X ((0 : ℝ) • w)) := by rw [zero_smul, hX0]; exact hψd.hasFDerivAt
    have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
    have h4 : (fun t : ℝ => t • w) =ᶠ[𝓝 0] ψ ∘ fun t => X (t • w) := by
      have h5 : Tendsto (fun t : ℝ => t • w) (𝓝 0) (𝓝 0) := by
        have := (envv_line_deriv w).continuousAt.tendsto
        rwa [zero_smul] at this
      exact (h5.eventually hinv).mono fun t ht => ht.symm
    exact (h3.congr_of_eventuallyEq h4).unique (envv_line_deriv w)
  -- the difference to the mean
  let mn : (Fin L × Fin L → Fin M.dim → ℝ) → MatIdx M.repDim → ℝ := fun ζ => ∑ p, spec.b_wt p • X (ζ p)
  have hproj : ∀ p, ContDiff ℝ 8 fun ζ : Fin L × Fin L → Fin M.dim → ℝ => ζ p := fun p => contDiff_apply ℝ _ p
  have hmns : ContDiff ℝ 8 mn := ContDiff.sum fun p _ => (hXs.comp (hproj p)).const_smul _
  have hmn0 : mn 0 = 0 := by simp only [mn, Pi.zero_apply, hX0, smul_zero, Finset.sum_const_zero]
  let g : (Fin L × Fin L → Fin M.dim → ℝ) → Fin M.dim → ℝ := fun ζ => ψ (mn ζ) - ∑ p, spec.b_wt p • ζ p
  have hgs : ContDiffAt ℝ 8 g 0 := by
    refine ContDiffAt.sub ?_ (ContDiff.sum fun p _ => (hproj p).const_smul _).contDiffAt
    exact ContDiffAt.comp (0 : Fin L × Fin L → Fin M.dim → ℝ) (by rw [hmn0]; exact hψ8) hmns.contDiffAt
  have hg0 : g 0 = 0 := by simp only [g, hmn0, hψ0, Pi.zero_apply, smul_zero, Finset.sum_const_zero, sub_zero]
  have hg1 : fderiv ℝ g 0 = 0 := by
    refine envv_fderiv_zero (hgs.differentiableAt (by norm_num)) fun v => ?_
    have h1 : HasDerivAt (fun t : ℝ => mn (t • v)) (∑ p, spec.b_wt p • κ (lieElt T (v p))) 0 := by
      refine HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_const_smul _ ?_
      exact envv_lin_deriv κ ((hasDerivAt_expMat T (v p)).sub_const (1 : EMat M.repDim))
    have h2 : HasFDerivAt ψ (fderiv ℝ ψ 0) (mn ((0 : ℝ) • v)) := by rw [zero_smul, hmn0]; exact hψd.hasFDerivAt
    have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
    have h4 : HasDerivAt (fun t : ℝ => ∑ p, spec.b_wt p • (t • v) p) (∑ p, spec.b_wt p • v p) 0 :=
      HasDerivAt.fun_sum fun p _ => (envv_line_deriv (v p)).fun_const_smul _
    have h5 := h3.sub h4
    rw [map_sum] at h5
    simp only [map_smul, hψ', sub_self] at h5
    exact h5
  obtain ⟨r₁, C₁, hr₁, hC₁, hjet⟩ := envv_jet_small2 hgs hg0 hg1
  obtain ⟨r₂, C₂, hr₂, hC₂, hjet'⟩ := envv_jet_small1 (g := mn) hmns.contDiffAt hmn0
  -- a ball on which the formula holds and the mean is in the tube
  have hev : ∀ᶠ z in 𝓝 (0 : MatIdx M.repDim → ℝ), ∑ k, z k ^ 2 < spec.δ ^ 2 ∧
      M.ρ (spec.proj (1 + matOf z)) = expMat T (ψ z) := by
    have h1 : Continuous fun z : MatIdx M.repDim → ℝ => ∑ k, z k ^ 2 := by fun_prop
    have h2 : ∀ᶠ z in 𝓝 (0 : MatIdx M.repDim → ℝ), ∑ k, z k ^ 2 < spec.δ ^ 2 :=
      h1.continuousAt.eventually_lt continuousAt_const (by simpa using pow_pos spec.hδ_pos 2)
    exact h2.and (hψ.mono fun z hz => hz.1)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨min (min r₁ r₂) (min 1 (ρ / (2 * C₂))), 1 + C₁, lt_min (lt_min hr₁ hr₂) (lt_min one_pos (by positivity)),
    by linarith, ?_⟩
  intro E _ _ ξ x D s hD hs hsr hξ
  have hs1 : s ≤ 1 := hsr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hξ' : EnvJet ξ x D s := envv_jet_pi hD hs.le hξ
  have h1 := hjet hD hs (hsr.trans ((min_le_left _ _).trans (min_le_left _ _))) hξ'
  have h2 := hjet' hD hs (hsr.trans ((min_le_left _ _).trans (min_le_right _ _))) hξ'
  have h3 : EnvJet (fun θ => ∑ p, spec.b_wt p • ξ θ p) x D (1 * s) := by
    refine envv_jet_comb _ hD hs.le (le_of_eq ?_) fun p _ => hξ p
    rw [← spec.hb_sum]; exact Finset.sum_congr rfl fun p _ => abs_of_nonneg (spec.hb_nonneg p)
  have hs2 : s ^ 2 ≤ s := by rw [sq]; exact mul_le_of_le_one_left hs.le hs1
  refine ⟨fun θ => ψ (mn (ξ θ)), ?_, ?_, ?_⟩
  · refine envv_jet_congr (envv_jet_mono hD le_rfl ?_ (envv_jet_add h3 h1)) (Eventually.of_forall fun θ => ?_)
    · nlinarith
    · simp only [g]; abel
  · exact envv_jet_mono hD le_rfl (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) h1
  · have hval : mn (ξ x) ∈ Metric.ball (0 : MatIdx M.repDim → ℝ) ρ := by
      rw [mem_ball_zero_iff]
      refine (envv_jet_size h2).trans_lt ?_
      have h4 : s ≤ ρ / (2 * C₂) := hsr.trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [le_div_iff₀ (by positivity)] at h4
      linarith
    filter_upwards [h2.1.continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds hval)] with θ hθ
    obtain ⟨h5, h6⟩ := hball _ hθ
    have h7 : 1 + matOf (mn (ξ θ)) = ∑ p, spec.b_wt p • expMat T (ξ θ p) := by
      have h8 : mn (ξ θ) = κ (∑ p, spec.b_wt p • expMat T (ξ θ p) - 1) := by
        have h9 : ∑ p, spec.b_wt p • expMat T (ξ θ p) - 1 = ∑ p, spec.b_wt p • (expMat T (ξ θ p) - 1) := by
          simp_rw [smul_sub, Finset.sum_sub_distrib]
          rw [← Finset.sum_smul, spec.hb_sum, one_smul]
        rw [h9, map_sum]
        exact Finset.sum_congr rfl fun p _ => (map_smul κ _ _).symm
      rw [h8]
      change 1 + matOf (matCoord _) = _
      rw [matOf_matCoord]; abel
    have h10 : ∑ p, spec.b_wt p • expMat T (ξ θ p) - 1 = matOf (mn (ξ θ)) := by rw [← h7]; abel
    refine ⟨?_, ?_⟩
    · rw [h10, frobNormSq_matOf]; exact h5
    · rw [← h7]; exact h6

/-! ### 2. Unitary factors -/

lemma envv_star_mul (g : M.G) : (M.ρ g)ᴴ * M.ρ g = 1 := M.ρ_unitary g

/-- A common unitary factor on the right does not change the Frobenius product. -/
lemma envv_frob_unitary (g : M.G) (A B : EMat M.repDim) :
    frobInner (A * (M.ρ g)ᴴ) (B * (M.ρ g)ᴴ) = frobInner A B := by
  unfold frobInner
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, Matrix.mul_assoc (Aᴴ * B), envv_star_mul, Matrix.mul_one]

lemma envv_proj_shift {L : ℕ} (spec : GroupObsSpec M L) (g : M.G) {A : EMat M.repDim}
    (hA : frobNormSq (A - 1) < spec.δ ^ 2) : M.ρ (spec.proj (A * M.ρ g)) = M.ρ (spec.proj A) * M.ρ g := by
  have h1 := proj_equivariant_on_tube M spec 1 g⁻¹ A ⟨1, by rw [map_one]; exact hA⟩
  have h2 : (M.ρ g⁻¹)ᴴ = M.ρ g := by
    have h3 := envv_star_mul (M := M) g⁻¹
    calc (M.ρ g⁻¹)ᴴ = (M.ρ g⁻¹)ᴴ * (M.ρ g⁻¹ * M.ρ g) := by rw [← map_mul, inv_mul_cancel, map_one, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, h3, Matrix.one_mul]
  rw [map_one, Matrix.one_mul, h2, inv_inv, one_mul] at h1
  rw [h1, map_mul]

/-! ### 3. The block mean in the window -/

section Window

variable {m L : ℕ} [NeZero m] [NeZero L] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : E → TorusConfig M m} {q : E → TorusConfig M (m * L)} {ξ : E → TorusSite (m * L) → Fin M.dim → ℝ}
  {y : E → TorusSite m → Fin M.dim → ℝ} {Y₀ : TorusSite m} {ρ : ℕ} {θ₀ : E} {D s : ℝ}

/-- A site of a block in the window. -/
lemma envv_pt_near {Y Y₀ : TorusSite m} {ρ : ℕ} (hY : L * torusSiteDist m Y Y₀ + 4 * L ≤ ρ) (p : Fin L × Fin L) :
    torusSiteDist (m * L) (blockCorner m L Y₀) (blockPt m L Y p) ≤ ρ := by
  have h1 := envv_corner_dist (L := L) Y₀ Y
  have h2 : torusSiteDist (m * L) (blockCorner m L Y) (blockPt m L Y p) ≤ 2 * L :=
    envv_same_block ((blockOf_corner Y).trans (blockOf_blockPt Y p).symm)
  have h3 := torusSiteDist_triangle (m * L) (blockCorner m L Y₀) (blockCorner m L Y) (blockPt m L Y p)
  rw [torusSiteDist_symm m Y₀ Y] at h1
  omega

/-- The block mean, turned back by the output spin of its block. -/
lemma EnvWin.mean_mat (hT : IsLieFrame M T) (h : EnvWin T V q ξ y Y₀ ρ θ₀ D s) (spec : GroupObsSpec M L)
    {Y : TorusSite m} (hY : L * torusSiteDist m Y Y₀ + 4 * L ≤ ρ) :
    ∀ᶠ θ in 𝓝 θ₀, blockMatrixMean M spec (readTorusBlock m L Y (q θ)) =
      (∑ p, spec.b_wt p • expMat T (ξ θ (blockPt m L Y p))) * M.ρ (V θ Y) := by
  have h1 : ∀ p, ∀ᶠ θ in 𝓝 θ₀, q θ (blockPt m L Y p) = expG M T (ξ θ (blockPt m L Y p)) * V θ Y := fun p => by
    have h2 := h.spin (blockPt m L Y p) (blockCorner m L Y₀) (blockOf_corner Y₀) (envv_pt_near hY p)
    rwa [blockOf_blockPt] at h2
  filter_upwards [eventually_all.mpr h1] with θ hθ
  unfold blockMatrixMean
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [readTorusBlock_apply, hθ p, map_mul, hT.rho_expG_eq, real_smul_mat, Matrix.smul_mul]

end Window

/-! ### 4. The coarse stack in the window -/

/-- **Coarse rows of the window** are of first order: their coefficients almost annihilate constants. -/
theorem envv_coarse_win (hT : IsLieFrame M T) : ∃ r₁ C : ℝ, 0 < r₁ ∧ 1 ≤ C ∧
    ∀ {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) {rn : ℕ}, (∀ d : ℝ, 𝒮.cut d ↔ d ≤ (rn : ℝ)) →
    ∀ {m : ℕ} [NeZero m] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : E → TorusConfig M m}
      {q : E → TorusConfig M (m * L)} {ξ : E → TorusSite (m * L) → Fin M.dim → ℝ}
      {y : E → TorusSite m → Fin M.dim → ℝ} {Y₀ : TorusSite m} {ρ : ℕ} {θ₀ : E} {D s : ℝ},
      EnvWin T V q ξ y Y₀ ρ θ₀ D s → s ≤ r₁ → ∀ F : CoarseRow m,
      L * torusSiteDist m (coarseTurn m F.1 F.2.2) Y₀ + rn ≤ ρ →
      ∃ X : E → EMat M.repDim, EnvJet X θ₀ D (C * opC 𝒮.fam * (s + cutTail 𝒮.fam.m_op rn L)) ∧
        ∀ᶠ θ in 𝓝 θ₀, 𝒮.coarseStack m (V θ) F * (M.ρ (V θ Y₀))ᴴ = X θ := by
  obtain ⟨r₁, C₁, hr₁, hC₁, hexp⟩ := envv_expErr T
  have n1 := norm_nonneg (1 : EMat M.repDim)
  refine ⟨r₁, C₁ + ‖(1 : EMat M.repDim)‖, hr₁, by linarith, ?_⟩
  intro L _ σ 𝒮 rn hcut m _ E _ _ V q ξ y Y₀ ρ θ₀ D s hw hs F hF
  have hD := hw.D_nonneg
  have hs0 := hw.s_pos
  have hw0 := StepModel.rowWeight_pos.le
  have hw1 := StepModel.rowWeight_le_one
  have hC := (opC_pos 𝒮.fam).le
  have hτ := (cutTail_pos 𝒮.fam.m_op rn L).le
  let c : TorusSite m → ℝ := fun Z => StepModel.rowWeight * 𝒮.kerX' m F.2 Z
  have hc1 : ∑ Z, |c Z| ≤ opC 𝒮.fam := by
    refine (Finset.sum_le_sum fun Z _ => ?_).trans (𝒮.kerX'_row m F.2)
    simp only [c]
    rw [abs_mul, abs_of_nonneg hw0]; exact mul_le_of_le_one_left (abs_nonneg _) hw1
  have hc2 : |∑ Z, c Z| ≤ opC 𝒮.fam * cutTail 𝒮.fam.m_op rn L := by
    simp only [c]
    rw [← Finset.mul_sum, abs_mul, abs_of_nonneg hw0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hw1).trans (𝒮.kerX'_sum_le m hcut F.2)
  refine ⟨fun θ => ∑ Z, c Z • expMat T (y θ (coarseTurn m F.1 Z)), ?_, ?_⟩
  · have h1 : EnvJet (fun θ => ∑ Z, c Z • (expMat T (y θ (coarseTurn m F.1 Z)) - 1)) θ₀ D (opC 𝒮.fam * (C₁ * s)) :=
      envv_jet_comb c hD (by positivity) hc1 fun Z _ => hexp hD hs0 hs (hw.chart_jet _)
    have h2 : EnvJet (fun _ : E => (∑ Z, c Z) • (1 : EMat M.repDim)) θ₀ D
        (opC 𝒮.fam * cutTail 𝒮.fam.m_op rn L * ‖(1 : EMat M.repDim)‖) := by
      refine envv_jet_const hD _ ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hc2 n1
    refine envv_jet_congr (envv_jet_mono hD le_rfl ?_ (envv_jet_add h1 h2)) (Eventually.of_forall fun θ => ?_)
    · have h3 : 0 ≤ opC 𝒮.fam * s * ‖(1 : EMat M.repDim)‖ := by positivity
      have h4 : 0 ≤ opC 𝒮.fam * cutTail 𝒮.fam.m_op rn L * C₁ := by positivity
      calc _ ≤ opC 𝒮.fam * (C₁ * s) + opC 𝒮.fam * cutTail 𝒮.fam.m_op rn L * ‖(1 : EMat M.repDim)‖ +
            (opC 𝒮.fam * s * ‖(1 : EMat M.repDim)‖ + opC 𝒮.fam * cutTail 𝒮.fam.m_op rn L * C₁) := by linarith
        _ = _ := by ring
    · beta_reduce
      simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
      abel
  · have h1 : ∀ Z, c Z ≠ 0 → ∀ᶠ θ in 𝓝 θ₀,
        M.ρ (V θ (coarseTurn m F.1 Z)) * (M.ρ (V θ Y₀))ᴴ = expMat T (y θ (coarseTurn m F.1 Z)) := fun Z hZ => by
      have h2 : 𝒮.kerX' m F.2 Z ≠ 0 := fun h0 => hZ (by simp only [c, h0, mul_zero])
      have h3 := 𝒮.kerX'_supp m hcut h2
      rw [torusL1Dist_eq_cast] at h3
      have h3' : L * torusSiteDist m F.2.2 Z ≤ rn := by exact_mod_cast h3
      have h4 := torusSiteDist_triangle m (coarseTurn m F.1 Z) (coarseTurn m F.1 F.2.2) Y₀
      have h5 : torusSiteDist m (coarseTurn m F.1 Z) (coarseTurn m F.1 F.2.2) = torusSiteDist m F.2.2 Z := by
        unfold coarseTurn; rw [torusSiteDist_squareAct, torusSiteDist_symm]
      rw [h5] at h4
      have h6 := Nat.mul_le_mul_left L h4
      rw [Nat.mul_add] at h6
      exact hw.out_mat hT (by omega)
    filter_upwards [eventually_all.mpr fun Z => eventually_imp_distrib_left.mpr (h1 Z)] with θ hθ
    unfold StepModel.coarseStack
    rw [real_smul_mat, Finset.smul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun Z _ => ?_
    rw [real_smul_mat, smul_smul, Matrix.smul_mul]
    change c Z • _ = _
    by_cases hZ : c Z = 0
    · rw [hZ, zero_smul, zero_smul]
    · rw [hθ Z hZ]

end PCMMassGap
