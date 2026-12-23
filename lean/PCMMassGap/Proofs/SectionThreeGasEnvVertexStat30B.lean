-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvVertexStatMat30B
public import PCMMassGap.Proofs.SectionThreeGasEnvVertexRows30B
import Mathlib

/-!
# Section 3, the gas of one step: the rows at the prediction

`v1.tex` lines 1044-1060. To first order in the output spins the affine problem has minimum zero: the field `P_h y`
solves all rows. So the rows at the prediction are of second order.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical Filter

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-! ### 1. The ratio of two spins -/

lemma envv_star_expMat (hT : IsLieFrame M T) (y : Fin M.dim → ℝ) : (expMat T y)ᴴ = expMat T (-y) := by
  have h1 : (M.ρ (expG M T y))ᴴ = M.ρ (expG M T y)⁻¹ := by
    calc (M.ρ (expG M T y))ᴴ = (M.ρ (expG M T y))ᴴ * (M.ρ (expG M T y) * M.ρ (expG M T y)⁻¹) := by
          rw [← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, M.ρ_unitary, Matrix.one_mul]
  rw [← hT.rho_expG_eq, h1]
  exact LogCurve.rho_inv_expG hT y

section Ratio

open scoped Matrix.Norms.Operator

/-- Coordinates of `exp y exp(-y')` minus `y - y'`. -/
noncomputable def relErr (T : Fin M.dim → EMat M.repDim) (p : (Fin M.dim → ℝ) × (Fin M.dim → ℝ)) : Fin M.dim → ℝ :=
  ecoL T (expMat T p.1 * expMat T (-p.2) - 1) - p.1 + p.2

theorem envv_relErr (hT : IsLieFrame M T) : ∃ r₁ C : ℝ, 0 < r₁ ∧ 1 ≤ C ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → (Fin M.dim → ℝ) × (Fin M.dim → ℝ)} {x : E} {D s : ℝ},
      0 ≤ D → 0 < s → s ≤ r₁ → EnvJet u x D s → EnvJet (fun θ => relErr T (u θ)) x D (C * s ^ 2) := by
  obtain ⟨-, -, h4, -, -⟩ := envv_lin_const (ecoL T)
  have h1 : ContDiff ℝ 8 fun p : (Fin M.dim → ℝ) × (Fin M.dim → ℝ) => expMat T p.1 :=
    expMat_contDiff8.comp contDiff_fst
  have h2 : ContDiff ℝ 8 fun p : (Fin M.dim → ℝ) × (Fin M.dim → ℝ) => expMat T (-p.2) :=
    expMat_contDiff8.comp contDiff_snd.neg
  have hs : ContDiff ℝ 8 (relErr T) :=
    ((h4.comp ((h1.mul h2).sub contDiff_const)).sub contDiff_fst).add contDiff_snd
  refine envv_jet_small2 (g := relErr T) hs.contDiffAt ?_ ?_
  · unfold relErr
    rw [Prod.fst_zero, Prod.snd_zero, neg_zero, expMat_zero, one_mul, sub_self, map_zero, sub_zero, add_zero]
  · refine envv_fderiv_zero (hs.differentiable (by norm_num)).differentiableAt fun v => ?_
    have e1 := hasDerivAt_expMat T v.1
    have e2 := hasDerivAt_expMat T (-v.2)
    have e3 := ((envv_lin_deriv (ecoL T) ((e1.mul e2).sub_const (1 : EMat M.repDim))).sub (envv_line_deriv v.1)).add
      (envv_line_deriv v.2)
    have e4 : ecoL T (lieElt T v.1 * expMat T ((0 : ℝ) • -v.2) + expMat T ((0 : ℝ) • v.1) * lieElt T (-v.2)) -
        v.1 + v.2 = 0 := by
      rw [zero_smul, zero_smul, expMat_zero, mul_one, one_mul, ← elieL_apply, ← elieL_apply, map_add, ecoL_lie hT,
        ecoL_lie hT]; abel
    rw [e4] at e3
    refine e3.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    change ecoL T (expMat T (t • v.1) * expMat T (-(t • v.2)) - 1) - t • v.1 + t • v.2 =
      ecoL T (expMat T (t • v.1) * expMat T (t • -v.2) - 1) - t • v.1 + t • v.2
    rw [smul_neg]

/-- **A combination of ratios of spins against its linear part.** -/
theorem envv_form_jet (hT : IsLieFrame M T) : ∃ r₁ C : ℝ, 0 < r₁ ∧ 1 ≤ C ∧
    ∀ {m L : ℕ} [NeZero m] [NeZero L] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : E → TorusConfig M m}
      {q : E → TorusConfig M (m * L)} {ξ : E → TorusSite (m * L) → Fin M.dim → ℝ}
      {y : E → TorusSite m → Fin M.dim → ℝ} {Y₀ : TorusSite m} {ρ : ℕ} {θ₀ : E} {D s : ℝ},
      EnvWin T V q ξ y Y₀ ρ θ₀ D s → s ≤ r₁ → s ≤ 1 →
      ∀ {κ : Type} [Fintype κ] (c : κ → ℝ) (site : κ → TorusSite m) (Y₁ : TorusSite m) {K τ : ℝ},
        ∑ k, |c k| ≤ K → |∑ k, c k| ≤ K * τ → 0 ≤ τ → L * torusSiteDist m Y₁ Y₀ ≤ ρ →
        (∀ k, c k ≠ 0 → L * torusSiteDist m (site k) Y₀ ≤ ρ) →
        EnvJet (fun θ a => ∑ k, c k * frobInner (T a) (M.ρ (V θ (site k)) * (M.ρ (V θ Y₁))ᴴ) -
          ∑ k, c k * y θ (site k) a) θ₀ D (C * K * (s ^ 2 + τ)) := by
  obtain ⟨r₁, C₁, hr₁, hC₁, hrel⟩ := envv_relErr hT
  have n1 := norm_nonneg (ecoL T (1 : EMat M.repDim))
  refine ⟨r₁, C₁ + (‖ecoL T (1 : EMat M.repDim)‖ + 1), hr₁, by linarith, ?_⟩
  intro m L _ _ E _ _ V q ξ y Y₀ ρ θ₀ D s hw hs hs1 κ _ c site Y₁ K τ hK hKτ hτ hY₁ hsite
  have hD := hw.D_nonneg
  have hs0 := hw.s_pos
  have hK0 : 0 ≤ K := (Finset.sum_nonneg fun k _ => abs_nonneg _).trans hK
  have h1 : EnvJet (fun θ => ∑ k, c k • relErr T (y θ (site k), y θ Y₁)) θ₀ D (K * (C₁ * s ^ 2)) :=
    envv_jet_comb c hD (by positivity) hK fun k _ => hrel hD hs0 hs (envv_jet_prodMk (hw.chart_jet _) (hw.chart_jet _))
  have h2 : EnvJet (fun θ => (∑ k, c k) • (ecoL T (1 : EMat M.repDim) - y θ Y₁)) θ₀ D
      (|∑ k, c k| * (‖ecoL T (1 : EMat M.repDim)‖ + s)) :=
    envv_jet_smul hD _ (envv_jet_sub (envv_jet_const hD _ le_rfl) (hw.chart_jet Y₁))
  refine envv_jet_congr (envv_jet_mono hD le_rfl ?_ (envv_jet_add h1 h2)) ?_
  · have h3 : |∑ k, c k| * (‖ecoL T (1 : EMat M.repDim)‖ + s) ≤ K * τ * (‖ecoL T (1 : EMat M.repDim)‖ + 1) :=
      mul_le_mul hKτ (by linarith) (by positivity) (by positivity)
    have h4 : 0 ≤ K * s ^ 2 * (‖ecoL T (1 : EMat M.repDim)‖ + 1) := by positivity
    have h5 : 0 ≤ K * τ * C₁ := by positivity
    calc _ ≤ K * (C₁ * s ^ 2) + K * τ * (‖ecoL T (1 : EMat M.repDim)‖ + 1) +
          (K * s ^ 2 * (‖ecoL T (1 : EMat M.repDim)‖ + 1) + K * τ * C₁) := by linarith
      _ = _ := by ring
  · have h3 : ∀ k, c k ≠ 0 → ∀ᶠ θ in 𝓝 θ₀, M.ρ (V θ (site k)) * (M.ρ (V θ Y₁))ᴴ =
        expMat T (y θ (site k)) * expMat T (-y θ Y₁) := fun k hk => by
      filter_upwards [hw.chart _ (hsite k hk), hw.chart _ hY₁] with θ e1 e2
      rw [e1, e2, map_mul, map_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (M.ρ (V θ Y₀)),
        rho_mul_star, Matrix.one_mul, hT.rho_expG_eq, hT.rho_expG_eq, envv_star_expMat hT]
    filter_upwards [eventually_all.mpr fun k => eventually_imp_distrib_left.mpr (h3 k)] with θ hθ
    funext a
    rw [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : c k = 0
    · simp [hk]
    · rw [hθ k hk, Pi.smul_apply, smul_eq_mul]
      change c k * ecoL T (expMat T (y θ (site k)) * expMat T (-y θ Y₁)) a - _ =
        c k * (ecoL T (expMat T (y θ (site k)) * expMat T (-y θ Y₁) - 1) a - y θ (site k) a + y θ Y₁ a) +
          c k * (ecoL T 1 a - y θ Y₁ a)
      rw [map_sub, Pi.sub_apply]; ring

end Ratio

/-! ### 2. Geometry of the rows -/

namespace GasData

variable {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

/-- One site of the cell of a row. -/
noncomputable def cellPt : Row m 𝒟.L → TorusSite (m * 𝒟.L)
  | .inl f => fineTurn m 𝒟.L f.1 f.2.2
  | .inr o => blockCorner m 𝒟.L (coarseTurn m o.1 o.2)

lemma envv_cellPt_ref (i : Row m 𝒟.L) : blockOfFine m 𝒟.L (𝒟.cellPt m i) = refRow i := by
  rcases i with f | o
  · rfl
  · exact PCMMassGap.blockOf_corner _

lemma envv_cellPt_mem (i : Row m 𝒟.L) : 𝒟.cellPt m i ∈ rowCell i := by
  rcases i with f | o
  · exact Finset.mem_singleton_self _
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, PCMMassGap.blockOf_corner _⟩

/-- A row reads fine sites near its cell only. -/
lemma envv_rowMat_near (hL : 6 ≤ 𝒟.L) {i : Row m 𝒟.L} {x : TorusSite (m * 𝒟.L)} (h : 𝒟.rowMat m i x ≠ 0) :
    torusSiteDist (m * 𝒟.L) (𝒟.cellPt m i) x ≤ kernelRange 𝒟.R + 2 * 𝒟.L := by
  rcases i with f | o
  · have h1 := 𝒟.rowMat_fine m (f := f) (y := x)
    split_ifs at h1 with h2
    · rw [torusSiteDist_symm] at h2
      exact h2.trans (Nat.le_add_right _ _)
    · exact absurd (abs_nonpos_iff.mp h1) h
  · have h1 := 𝒟.torusQ_le_one m hL (coarseTurn m o.1 o.2) x
    split_ifs at h1 with h2
    · exact (envv_same_block ((PCMMassGap.blockOf_corner _).trans h2)).trans (Nat.le_add_left _ _)
    · refine absurd ?_ h
      change -(StepModel.rowWeight * torusQ smoothL5Profile1D 𝒟.L m (coarseTurn m o.1 o.2) x) = 0
      rw [abs_nonpos_iff.mp h1]; ring

/-- The field `P_h y - y_{[x]}`, for all colors. -/
noncomputable def solVec (y : TorusSite m → Fin M.dim → ℝ) (x : TorusSite (m * 𝒟.L)) (a : Fin M.dim) : ℝ :=
  𝒟.model.solAng m (fun Y => y Y a) x

/-- An affine row plus the linear part of the field that solves the rows. -/
noncomputable def rowRes (V : TorusConfig M m) (y : TorusSite m → Fin M.dim → ℝ) (i : Row m 𝒟.L) (a : Fin M.dim) : ℝ :=
  𝒟.affRow m V i a + ∑ x, 𝒟.rowMat m i x * 𝒟.solVec m y x a

lemma envv_solVec_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {y : E → TorusSite m → Fin M.dim → ℝ}
    {θ₀ : E} {D s : ℝ} (hD : 0 ≤ D) (hs : 0 ≤ s) (hy : ∀ Y, EnvJet (fun θ => y θ Y) θ₀ D s) (x : TorusSite (m * 𝒟.L)) :
    EnvJet (fun θ => 𝒟.solVec m (y θ) x) θ₀ D ((𝒟.fam.C0 + 1) * s) := by
  have h1 : EnvJet (fun θ => ∑ Y, 𝒟.model.kerP m x Y • y θ Y) θ₀ D (𝒟.fam.C0 * s) :=
    envv_jet_comb _ hD hs (𝒟.model.envv_P_row m x) fun Y _ => hy Y
  refine envv_jet_congr (envv_jet_mono hD le_rfl (le_of_eq (by ring)) (envv_jet_sub h1 (hy (blockOfFine m 𝒟.L x))))
    (Eventually.of_forall fun θ => ?_)
  funext a
  beta_reduce
  rw [Pi.sub_apply, Finset.sum_apply]
  rfl

end GasData

/-- **The rows at the field that solves them** are of second order. -/
theorem envv_rowRes_jet (hT : IsLieFrame M T) : ∃ r₁ C : ℝ, 0 < r₁ ∧ 1 ≤ C ∧
    ∀ {σ : ℝ} (𝒟 : GasData M σ), 𝒟.T = T → 6 ≤ 𝒟.L → 𝒟.fam.C_hist / (𝒟.fam.m_op ^ 2 * (𝒟.L : ℝ)) ≤ 1 / 1350 →
    ∀ (m : ℕ) [NeZero m] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {V : E → TorusConfig M m} {q : E → TorusConfig M (m * 𝒟.L)} {ξ : E → TorusSite (m * 𝒟.L) → Fin M.dim → ℝ}
      {y : E → TorusSite m → Fin M.dim → ℝ} {Y₀ : TorusSite m} {ρ : ℕ} {θ₀ : E} {D s : ℝ},
      EnvWin T V q ξ y Y₀ ρ θ₀ D s → s ≤ r₁ → s ≤ 1 →
      cutTail 𝒟.fam.m_op (kernelRange 𝒟.R) 𝒟.L ≤ s ^ 2 → ∀ i : GasData.Row m 𝒟.L,
      𝒟.L * torusSiteDist m (GasData.refRow i) Y₀ + (2 * kernelRange 𝒟.R + 3 * 𝒟.L) ≤ ρ →
      EnvJet (fun θ => 𝒟.rowRes m (V θ) (y θ) i) θ₀ D (C * opC 𝒟.fam ^ 2 * (1 + 𝒟.fam.C0) * s ^ 2) := by
  obtain ⟨r₁, C₁, hr₁, hC₁, hform⟩ := envv_form_jet hT
  refine ⟨r₁, 4 * C₁ + 3, hr₁, by linarith, ?_⟩
  intro σ 𝒟 hT' hL hhist m _ E _ _ V q ξ y Y₀ ρ θ₀ D s hw hs hs1 htail i hi
  have hD := hw.D_nonneg
  have hs0 := hw.s_pos
  have hO := one_le_opC 𝒟.fam
  have hC0 := 𝒟.fam.hC0
  have hw0 := StepModel.rowWeight_pos.le
  have hw1 := StepModel.rowWeight_le_one
  have hcut : ∀ d : ℝ, 𝒟.model.cut d ↔ d ≤ ((kernelRange 𝒟.R : ℕ) : ℝ) := fun d => Iff.rfl
  set τ := cutTail 𝒟.fam.m_op (kernelRange 𝒟.R) 𝒟.L with hτ
  have hτ0 : 0 ≤ τ := (cutTail_pos _ _ _).le
  have hlin : ∀ θ a, ∑ x, 𝒟.rowMat m i x * 𝒟.solVec m (y θ) x a =
      𝒟.model.linAng m (𝒟.model.solAng m fun Y => y θ Y a) i := fun θ a => by
    have h1 := 𝒟.spin_linRow_eq m (fun x _ => 𝒟.model.solAng m (fun Y => y θ Y a) x) i a
    rw [show ∑ x, 𝒟.rowMat m i x * 𝒟.solVec m (y θ) x a =
      𝒟.linRow m (fun x _ => 𝒟.model.solAng m (fun Y => y θ Y a) x) i a from h1.symm]
    rcases i with f | o <;> rfl
  -- one estimate for both kinds of rows
  have key : ∀ {κ : Type} [Fintype κ] (c : κ → ℝ) (site : κ → TorusSite m) (g : Fin 8) (b : TorusSite m → ℝ),
      ∑ k, |c k| ≤ 2 * opC 𝒟.fam ^ 2 → |∑ k, c k| ≤ 2 * opC 𝒟.fam ^ 2 * τ →
      (∀ k, c k ≠ 0 → 𝒟.L * torusSiteDist m (site k) (GasData.refRow i) ≤ 2 * kernelRange 𝒟.R + 3 * 𝒟.L) →
      ∑ Z, |b Z| ≤ 3 * opC 𝒟.fam ^ 2 * (1 + 𝒟.fam.C0) * τ →
      (∀ θ a, 𝒟.affRow m (V θ) i a = ∑ k, c k * frobInner (T a) (M.ρ (V θ (site k)) *
        (M.ρ (V θ (GasData.refRow i)))ᴴ)) →
      (∀ θ a, 𝒟.model.linAff m (fun Y => y θ Y a) i = ∑ k, c k * y θ (site k) a) →
      (∀ θ a, 𝒟.model.linAng m (𝒟.model.solAng m fun Y => y θ Y a) i + 𝒟.model.linAff m (fun Y => y θ Y a) i =
        ∑ Z, b Z * y θ (coarseTurn m g Z) a) →
      EnvJet (fun θ => 𝒟.rowRes m (V θ) (y θ) i) θ₀ D ((4 * C₁ + 3) * opC 𝒟.fam ^ 2 * (1 + 𝒟.fam.C0) * s ^ 2) := by
    intro κ _ c site g b hc1 hc2 hsite hb haff hla hsol
    have h1 := hform hw hs hs1 c site (GasData.refRow i) hc1 hc2 hτ0 (by omega) fun k hk => by
      have h2 := Nat.mul_le_mul_left 𝒟.L (torusSiteDist_triangle m (site k) (GasData.refRow i) Y₀)
      rw [Nat.mul_add] at h2
      have := hsite k hk
      omega
    have h2 : EnvJet (fun θ => ∑ Z, b Z • y θ (coarseTurn m g Z)) θ₀ D
        (3 * opC 𝒟.fam ^ 2 * (1 + 𝒟.fam.C0) * τ * s) := envv_jet_comb b hD hs0.le hb fun Z _ => hw.chart_jet _
    refine envv_jet_congr (envv_jet_mono hD le_rfl ?_ (envv_jet_add h1 h2)) (Eventually.of_forall fun θ => ?_)
    · have e1 : C₁ * (2 * opC 𝒟.fam ^ 2) * (s ^ 2 + τ) ≤ 4 * C₁ * opC 𝒟.fam ^ 2 * (1 + 𝒟.fam.C0) * s ^ 2 := by
        have e2 : 0 ≤ 4 * C₁ * opC 𝒟.fam ^ 2 * 𝒟.fam.C0 * s ^ 2 := by positivity
        calc _ ≤ C₁ * (2 * opC 𝒟.fam ^ 2) * (s ^ 2 + s ^ 2) := by gcongr
          _ = 4 * C₁ * opC 𝒟.fam ^ 2 * s ^ 2 := by ring
          _ ≤ _ := by linarith
      have e3 : 3 * opC 𝒟.fam ^ 2 * (1 + 𝒟.fam.C0) * τ * s ≤ 3 * opC 𝒟.fam ^ 2 * (1 + 𝒟.fam.C0) * s ^ 2 := by
        calc _ ≤ 3 * opC 𝒟.fam ^ 2 * (1 + 𝒟.fam.C0) * s ^ 2 * 1 := by gcongr
          _ = _ := mul_one _
      linarith
    · funext a
      beta_reduce
      rw [Pi.add_apply, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      unfold GasData.rowRes
      rw [hlin, ← hsol, ← haff, ← hla]; ring
  rcases i with f | o
  · obtain ⟨h1, h2⟩ := 𝒟.model.envv_cofF_bound m hcut f
    refine key (𝒟.model.cofF m f) (StepModel.sitF m 𝒟.L f) f.1 (fun Z => StepModel.rowWeight * 𝒟.model.errF m f.2 Z)
      h1 h2 (fun k hk => 𝒟.model.envv_sitF_dist m hcut hk) ?_ (fun θ a => ?_) (fun θ a => ?_) fun θ a => ?_
    · refine le_trans (Finset.sum_le_sum fun Z _ => ?_) (𝒟.model.envv_errF_le m hcut hL f.2)
      rw [abs_mul, abs_of_nonneg hw0]; exact mul_le_of_le_one_left (abs_nonneg _) hw1
    · have h3 := 𝒟.model.envv_affF_form m (V θ) f a
      rw [show 𝒟.model.T = T from hT'] at h3
      exact h3
    · exact 𝒟.model.envv_linAff_F m _ f
    · exact 𝒟.model.envv_solve_F m hL hhist _ f
  · obtain ⟨h1, h2⟩ := 𝒟.model.envv_cofO_bound m hcut o
    refine key (𝒟.model.cofO m o) (StepModel.sitO m o) o.1 (fun Z => -(StepModel.rowWeight * 𝒟.model.errO m o.2 Z))
      h1 h2 (fun k hk => 𝒟.model.envv_sitO_dist m hcut hk) ?_ (fun θ a => ?_) (fun θ a => ?_) fun θ a => ?_
    · refine le_trans (Finset.sum_le_sum fun Z _ => ?_) (𝒟.model.envv_errO_le m hcut hL o.2)
      rw [abs_neg, abs_mul, abs_of_nonneg hw0]; exact mul_le_of_le_one_left (abs_nonneg _) hw1
    · have h3 := 𝒟.model.envv_affO_form m (V θ) o a
      rw [show 𝒟.model.T = T from hT'] at h3
      exact h3
    · exact 𝒟.model.envv_linAff_O m _ o
    · exact 𝒟.model.envv_solve_O m hL hhist _ o

/-- A square against an exponential. -/
lemma envv_sq_exp {c R : ℝ} (hc : 0 < c) (hR : 1 ≤ R) :
    (4 * R + 1) ^ 2 * Real.exp (-(c * R)) ≤ 200 / c ^ 2 * Real.exp (-(c / 2 * R)) := by
  have h1 : (c / 2 * R) ^ 2 / 2 ≤ Real.exp (c / 2 * R) := by
    have := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ c / 2 * R)
    have h2 : 0 ≤ c / 2 * R := by positivity
    linarith
  have h2 : (4 * R + 1) ^ 2 ≤ 200 / c ^ 2 * Real.exp (c / 2 * R) := by
    calc (4 * R + 1) ^ 2 ≤ (5 * R) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      _ = 200 / c ^ 2 * ((c / 2 * R) ^ 2 / 2) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  calc _ ≤ 200 / c ^ 2 * Real.exp (c / 2 * R) * Real.exp (-(c * R)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **Rows at the prediction.** -/
theorem envv_stat (hT : IsLieFrame M T) : ∃ r₁ C c : EnvConst M,
    (∀ (L : ℕ) [NeZero L] fam spec B, 0 < r₁ L fam spec B ∧ 1 ≤ C L fam spec B ∧ 0 < c L fam spec B) ∧
    ∀ {σ : ℝ} (𝒟 : GasData M σ) {B s : ℝ},
      𝒟.EnvSmall T B (r₁ 𝒟.L 𝒟.fam 𝒟.spec B) (c 𝒟.L 𝒟.fam 𝒟.spec B) s →
    ∀ (m : ℕ) [NeZero m] (Pt : Finset (Seed m 𝒟.L)) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {V : E → TorusConfig M m} {q : E → TorusConfig M (m * 𝒟.L)} {ξ : E → TorusSite (m * 𝒟.L) → Fin M.dim → ℝ}
      (u : TorusConfig M (m * 𝒟.L)) {y : E → TorusSite m → Fin M.dim → ℝ} {Y₀ : TorusSite m} {θ₀ : E} {D : ℝ},
      EnvWin T V q ξ y Y₀ 𝒟.envRad θ₀ D s → 𝒟.EnvFar m Pt Y₀ →
      ∀ i : GasData.Row m 𝒟.L, (∀ x ∈ GasData.rowCell i, blockOfFine m 𝒟.L x = Y₀) →
      EnvJet (fun θ a => 𝒟.linRow m (𝒟.mean m Pt (V θ) u) i a + 𝒟.affRow m (V θ) i a) θ₀ D
        (C 𝒟.L 𝒟.fam 𝒟.spec B * s ^ 2) := by
  obtain ⟨r₀, C₁, hr₀, hC₁, hres⟩ := envv_rowRes_jet hT
  obtain ⟨Kq, cq, hKq, hcq, hcov⟩ := envq_cov_bounds
  let c' : EnvConst M := fun L _ fam _ _ => if 6 ≤ L then cq L fam else 1
  have hc' : ∀ (L : ℕ) [NeZero L] fam spec B, 0 < c' L fam spec B := fun L _ fam spec B => by
    simp only [c']; split_ifs with h
    · exact hcq L fam h
    · exact one_pos
  let Ce : EnvConst M := fun L _ fam _ _ => C₁ * opC fam ^ 2 * (1 + fam.C0)
  let Cη : EnvConst M := fun L _ fam spec B => Kq L fam * (200 / c' L fam spec B ^ 2)
  let C : EnvConst M := fun L _ fam spec B => max 1 (Ce L fam spec B + (opC fam + 1) *
    (Cη L fam spec B * (fam.C0 + 1) + envqK2 fam * (16 * opC fam * Ce L fam spec B)))
  let cc : EnvConst M := fun L _ fam spec B => min (fam.m_op / L) (c' L fam spec B)
  refine ⟨fun L _ fam _ _ => min r₀ (1 / Kq L fam), C, cc, fun L _ fam spec B => ⟨?_, le_max_left _ _, ?_⟩, ?_⟩
  · have := hKq L fam
    exact lt_min hr₀ (by positivity)
  · exact lt_min (div_pos fam.hm_op (by exact_mod_cast NeZero.pos L)) (hc' L fam spec B)
  intro σ 𝒟 B s hS m _ Pt E _ _ V q ξ u y Y₀ θ₀ D hw hfar i₀ hi₀
  have hL := hS.six_le
  have hD := hw.D_nonneg
  have hs0 := hw.s_pos
  have hs1 := hS.s_le_one
  have hrng := hS.rng
  have hRL := 𝒟.envv_L_le_R hrng
  have hrR : 1000 * kernelRange 𝒟.R ≤ 𝒟.R := Nat.mul_div_le _ _
  have hrad : 𝒟.envRad = 𝒟.R + 4 * 𝒟.L := rfl
  have hO := one_le_opC 𝒟.fam
  have hC0 := 𝒟.fam.hC0
  have hK2 := envq_K2_pos 𝒟.fam hL
  have hKq1 := hKq 𝒟.L 𝒟.fam
  have hsr : s ≤ min r₀ (1 / Kq 𝒟.L 𝒟.fam) := hS.s_le
  have hcc : c' 𝒟.L 𝒟.fam 𝒟.spec B = cq 𝒟.L 𝒟.fam := by simp only [c', hL, ite_true]
  have hcq0 : 0 < cq 𝒟.L 𝒟.fam := hcq _ _ hL
  have hss : s ^ 2 ≤ s := by rw [sq]; exact mul_le_of_le_one_left hs0.le hs1
  -- the two exponentially small numbers
  have hrn0 : (0 : ℝ) ≤ kernelRange 𝒟.R := Nat.cast_nonneg _
  have hrRr : 1000 * (kernelRange 𝒟.R : ℝ) ≤ 𝒟.R := by exact_mod_cast hrR
  have hR1 : (1 : ℝ) ≤ 𝒟.R := by exact_mod_cast (by omega : 1 ≤ 𝒟.R)
  have htail : 𝒟.envTail (cc 𝒟.L 𝒟.fam 𝒟.spec B) ≤ s ^ 2 := hS.tail
  have htail1 : cutTail 𝒟.fam.m_op (kernelRange 𝒟.R) 𝒟.L ≤ s ^ 2 := by
    refine le_trans ?_ htail
    unfold cutTail GasData.envTail
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    calc cc 𝒟.L 𝒟.fam 𝒟.spec B * (kernelRange 𝒟.R : ℝ) ≤ 𝒟.fam.m_op / 𝒟.L * (kernelRange 𝒟.R : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hrn0
      _ = _ := by ring
  have htail2 : Real.exp (-(cq 𝒟.L 𝒟.fam / 2 * 𝒟.R)) ≤ s ^ 2 := by
    refine le_trans ?_ htail
    unfold GasData.envTail
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    calc cc 𝒟.L 𝒟.fam 𝒟.spec B * (kernelRange 𝒟.R : ℝ) ≤ cq 𝒟.L 𝒟.fam * (kernelRange 𝒟.R : ℝ) :=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans hcc.le) hrn0
      _ ≤ cq 𝒟.L 𝒟.fam / 2 * 𝒟.R := by nlinarith
  have hok : 𝒟.envqOK (Kq 𝒟.L 𝒟.fam) (cq 𝒟.L 𝒟.fam) :=
    { six_le := hL, hist := hS.hist, prec := hS.prec, rng := by omega
      small := by
        have h1 : Real.exp (-(cq 𝒟.L 𝒟.fam * 𝒟.R)) ≤ s := by
          refine (Real.exp_le_exp.mpr (neg_le_neg ?_)).trans (htail2.trans hss)
          have : 0 ≤ cq 𝒟.L 𝒟.fam * 𝒟.R := by positivity
          linarith
        have h2 : s ≤ 1 / Kq 𝒟.L 𝒟.fam := hsr.trans (min_le_right _ _)
        rw [le_div_iff₀ (by linarith)] at h2
        calc _ ≤ Kq 𝒟.L 𝒟.fam * s := mul_le_mul_of_nonneg_left h1 (by linarith)
          _ ≤ 1 := by linarith }
  have hmat := hcov 𝒟 hok m Pt
  have hEcol : ∀ x, ∑ z, |𝒟.envqE m Pt z x| ≤ Cη 𝒟.L 𝒟.fam 𝒟.spec B * s ^ 2 := fun x => by
    refine (𝒟.envv_E_col m hmat (by positivity) x).trans ?_
    have h1 := envv_sq_exp hcq0 hR1
    calc _ = Kq 𝒟.L 𝒟.fam * ((4 * (𝒟.R : ℝ) + 1) ^ 2 * Real.exp (-(cq 𝒟.L 𝒟.fam * 𝒟.R))) := by ring
      _ ≤ Kq 𝒟.L 𝒟.fam * (200 / cq 𝒟.L 𝒟.fam ^ 2 * s ^ 2) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by linarith)
          exact mul_le_mul_of_nonneg_left htail2 (by positivity)
      _ = _ := by simp only [Cη]; rw [hcc]; ring
  -- geometry around the row
  set z₀ := 𝒟.cellPt m i₀ with hz₀
  have hb₀ : blockOfFine m 𝒟.L z₀ = Y₀ := hi₀ _ (𝒟.envv_cellPt_mem m i₀)
  have hstep : ∀ x y' i, 𝒟.rowMat m i₀ x ≠ 0 → 𝒟.winCov m Pt x y' ≠ 0 → 𝒟.rowMat m i y' ≠ 0 →
      torusSiteDist (m * 𝒟.L) z₀ y' ≤ 2 * kernelRange 𝒟.R + 2 * 𝒟.L ∧
      torusSiteDist (m * 𝒟.L) z₀ (𝒟.cellPt m i) ≤ 3 * kernelRange 𝒟.R + 4 * 𝒟.L := by
    intro x y' i h1 h2 h3
    have e1 := 𝒟.envv_rowMat_near m hL h1
    rw [← hz₀] at e1
    have e2 := 𝒟.winCov_supp m h2
    rw [torusL1Dist_eq_cast] at e2
    have e2' : torusSiteDist (m * 𝒟.L) x y' ≤ kernelRange 𝒟.R := by exact_mod_cast e2
    have e3 := 𝒟.envv_rowMat_near m hL h3
    have e4 := torusSiteDist_triangle (m * 𝒟.L) z₀ x y'
    have e5 := torusSiteDist_triangle (m * 𝒟.L) z₀ y' (𝒟.cellPt m i)
    rw [torusSiteDist_symm (m * 𝒟.L) y' (𝒟.cellPt m i)] at e5
    omega
  have hjet : ∀ i, torusSiteDist (m * 𝒟.L) z₀ (𝒟.cellPt m i) ≤ 3 * kernelRange 𝒟.R + 4 * 𝒟.L →
      EnvJet (fun θ => 𝒟.rowRes m (V θ) (y θ) i) θ₀ D (Ce 𝒟.L 𝒟.fam 𝒟.spec B * s ^ 2) := fun i hi => by
    refine hres 𝒟 hS.T_eq hL hS.hist m hw (hsr.trans (min_le_left _ _)) hs1 htail1 i ?_
    have h1 := envv_block_dist (𝒟.cellPt m i) z₀
    rw [𝒟.envv_cellPt_ref m, hb₀, torusSiteDist_symm (m * 𝒟.L) (𝒟.cellPt m i) z₀] at h1
    rw [hrad]; omega
  -- the rows at the prediction
  have hform : ∀ θ, (fun a => 𝒟.linRow m (𝒟.mean m Pt (V θ) u) i₀ a + 𝒟.affRow m (V θ) i₀ a) =
      𝒟.rowRes m (V θ) (y θ) i₀ + ∑ x, 𝒟.rowMat m i₀ x • (∑ z, 𝒟.envqE m Pt z x • 𝒟.solVec m (y θ) z -
        ∑ y', 𝒟.winCov m Pt x y' • ∑ i, 𝒟.rowMat m i y' • 𝒟.rowRes m (V θ) (y θ) i) := by
    intro θ
    funext a
    rw [𝒟.spin_linRow_eq m, Pi.add_apply, Finset.sum_apply]
    unfold GasData.rowRes
    rw [add_comm (∑ x, _) (𝒟.affRow m (V θ) i₀ a), add_assoc, ← Finset.sum_add_distrib]
    refine congrArg (𝒟.affRow m (V θ) i₀ a + ·) (Finset.sum_congr rfl fun x _ => ?_)
    by_cases hx : 𝒟.rowMat m i₀ x = 0
    · simp [hx]
    have hxh : x ∉ 𝒟.hole m Pt := 𝒟.envv_not_hole m hfar hb₀ ((𝒟.envv_rowMat_near m hL hx).trans (by omega))
    have hr10 : 10 * (𝒟.L : ℝ) ≤ (kernelRange 𝒟.R : ℝ) := by exact_mod_cast (by omega : 10 * 𝒟.L ≤ kernelRange 𝒟.R)
    have h1 := 𝒟.envv_mean_split m hL hr10 (V θ) u a (fun z => 𝒟.solVec m (y θ) z a)
      (fun i => 𝒟.rowRes m (V θ) (y θ) i a) hxh fun y' i hy hi => by
        obtain ⟨h2, h3⟩ := hstep x y' i hx hy hi
        refine ⟨𝒟.envv_not_hole m hfar hb₀ (h2.trans (by omega)), fun z hz => ?_, ?_⟩
        · have h4 := 𝒟.envv_rowMat_near m hL hz
          have h5 := torusSiteDist_triangle (m * 𝒟.L) z₀ (𝒟.cellPt m i) z
          exact 𝒟.envv_not_hole m hfar hb₀ (by omega)
        · unfold GasData.rowRes; ring
    rw [h1, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Finset.sum_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    unfold GasData.rowRes
    ring
  have hCe0 : 0 ≤ Ce 𝒟.L 𝒟.fam 𝒟.spec B := by simp only [Ce]; positivity
  have hCη0 : 0 ≤ Cη 𝒟.L 𝒟.fam 𝒟.spec B := by
    have := hc' 𝒟.L 𝒟.fam 𝒟.spec B
    simp only [Cη]; positivity
  have hinner : ∀ x, 𝒟.rowMat m i₀ x ≠ 0 → EnvJet (fun θ => ∑ z, 𝒟.envqE m Pt z x • 𝒟.solVec m (y θ) z -
      ∑ y', 𝒟.winCov m Pt x y' • ∑ i, 𝒟.rowMat m i y' • 𝒟.rowRes m (V θ) (y θ) i) θ₀ D
        ((Cη 𝒟.L 𝒟.fam 𝒟.spec B * (𝒟.fam.C0 + 1) +
          envqK2 𝒟.fam * (16 * opC 𝒟.fam * Ce 𝒟.L 𝒟.fam 𝒟.spec B)) * s ^ 2) := by
    intro x hx
    have h1 := envv_jet_comb (fun z => 𝒟.envqE m Pt z x) hD (by positivity : 0 ≤ (𝒟.fam.C0 + 1) * s) (hEcol x)
      fun z _ => 𝒟.envv_solVec_jet m hD hs0.le hw.chart_jet z
    have h2 := envv_jet_comb (fun y' => 𝒟.winCov m Pt x y') (f := fun y' θ =>
        ∑ i, 𝒟.rowMat m i y' • 𝒟.rowRes m (V θ) (y θ) i) (x := θ₀) hD
      (by positivity : 0 ≤ 16 * opC 𝒟.fam * (Ce 𝒟.L 𝒟.fam 𝒟.spec B * s ^ 2))
      (𝒟.envv_winCov_row m hL hS.hist hS.prec Pt x) fun y' hy =>
        envv_jet_comb (fun i => 𝒟.rowMat m i y') hD (by positivity) (𝒟.envv_rowMat_col m hL y') fun i hi =>
          hjet i (hstep x y' i hx hy hi).2
    refine envv_jet_mono hD le_rfl ?_ (envv_jet_sub h1 h2)
    have h3 : Cη 𝒟.L 𝒟.fam 𝒟.spec B * s ^ 2 * ((𝒟.fam.C0 + 1) * s) ≤
        Cη 𝒟.L 𝒟.fam 𝒟.spec B * s ^ 2 * ((𝒟.fam.C0 + 1) * 1) := by gcongr
    calc _ ≤ Cη 𝒟.L 𝒟.fam 𝒟.spec B * s ^ 2 * ((𝒟.fam.C0 + 1) * 1) +
          envqK2 𝒟.fam * (16 * opC 𝒟.fam * (Ce 𝒟.L 𝒟.fam 𝒟.spec B * s ^ 2)) := by linarith
      _ = _ := by ring
  have h0 := hjet i₀ (by rw [← hz₀, torusSiteDist_self]; exact Nat.zero_le _)
  have hsum := envv_jet_comb (fun x => 𝒟.rowMat m i₀ x) hD (by positivity) (𝒟.spin_rowMat_row m hL i₀) hinner
  refine envv_jet_congr (envv_jet_mono hD le_rfl ?_ (envv_jet_add h0 hsum)) (Eventually.of_forall hform)
  calc _ = (Ce 𝒟.L 𝒟.fam 𝒟.spec B + (opC 𝒟.fam + 1) * (Cη 𝒟.L 𝒟.fam 𝒟.spec B * (𝒟.fam.C0 + 1) +
        envqK2 𝒟.fam * (16 * opC 𝒟.fam * Ce 𝒟.L 𝒟.fam 𝒟.spec B))) * s ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end PCMMassGap
