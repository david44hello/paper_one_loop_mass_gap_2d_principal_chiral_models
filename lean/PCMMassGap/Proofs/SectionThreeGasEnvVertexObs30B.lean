-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvVertexTube30B
import Mathlib

/-!
# Section 3, the gas of one step: observation rows and the projection error

`v1.tex` lines 957-966, 988-993 and 1067-1072. The nearest-point projection is smooth near the group.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical Filter

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

open scoped Matrix.Norms.Operator in
/-- **The projected mean of a block of the window**, with all identities that the rows use. -/
theorem envv_mean_win (hT : IsLieFrame M T) {L : ℕ} [NeZero L] (spec : GroupObsSpec M L) : ∃ r₁ C : ℝ, 0 < r₁ ∧ 1 ≤ C ∧
    ∀ {m : ℕ} [NeZero m] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : E → TorusConfig M m}
      {q : E → TorusConfig M (m * L)} {ξ : E → TorusSite (m * L) → Fin M.dim → ℝ}
      {y : E → TorusSite m → Fin M.dim → ℝ} {Y₀ : TorusSite m} {ρ : ℕ} {θ₀ : E} {D s : ℝ},
      EnvWin T V q ξ y Y₀ ρ θ₀ D s → s ≤ r₁ → ∀ Y : TorusSite m, L * torusSiteDist m Y Y₀ + 4 * L ≤ ρ →
      ∃ (φ : E → Fin M.dim → ℝ) (W : E → EMat M.repDim),
        -- the row `1 - P(m) V*` against its tangent part
        EnvJet (fun θ => 1 - expMat T (φ θ) +
          lieElt T (∑ p, spec.b_wt p • ξ θ (blockPt m L Y p))) θ₀ D (C * s ^ 2) ∧
        -- the projection error `(m - P(m)) V*`
        EnvJet W θ₀ D (C * s ^ 2) ∧
        ∀ᶠ θ in 𝓝 θ₀, inObsTube M spec (readTorusBlock m L Y (q θ)) ∧
          M.ρ (spec.proj (blockMatrixMean M spec (readTorusBlock m L Y (q θ)))) = expMat T (φ θ) * M.ρ (V θ Y) ∧
          blockMatrixMean M spec (readTorusBlock m L Y (q θ)) -
            M.ρ (spec.proj (blockMatrixMean M spec (readTorusBlock m L Y (q θ)))) = W θ * M.ρ (V θ Y) := by
  obtain ⟨r₁, C₁, hr₁, hC₁, hcore⟩ := envv_mean_core hT spec
  obtain ⟨r₂, C₂, hr₂, hC₂, hone⟩ := envv_oneErr T
  obtain ⟨Ce, hCe, -, -, helie⟩ := envv_lin_const (elieL T)
  have hr2 : 0 < r₂ / C₁ := by positivity
  refine ⟨min r₁ (min r₂ (r₂ / C₁)), C₂ * C₁ ^ 2 + Ce * C₁ + C₂, lt_min hr₁ (lt_min hr₂ hr2), ?_, ?_⟩
  · have : 0 ≤ C₂ * C₁ ^ 2 := by positivity
    have : 0 ≤ Ce * C₁ := by positivity
    linarith
  intro m _ E _ _ V q ξ y Y₀ ρ θ₀ D s hw hs Y hY
  have hD := hw.D_nonneg
  have hs0 := hw.s_pos
  have hξ : ∀ p, EnvJet (fun θ => ξ θ (blockPt m L Y p)) θ₀ D s := fun p =>
    hw.ang_jet _ (blockCorner m L Y₀) (blockOf_corner Y₀) (envv_pt_near hY p)
  obtain ⟨φ, hφ, hdiff, hev⟩ := hcore (ξ := fun θ p => ξ θ (blockPt m L Y p)) hD hs0 (hs.trans (min_le_left _ _)) hξ
  have hsC : C₁ * s ≤ r₂ := by
    have h1 := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by linarith)] at h1
    linarith
  have h1 := hone hD (by positivity : 0 < C₁ * s) hsC hφ
  have h2 := helie hD hdiff
  have h3 : EnvJet (fun θ => ∑ p, spec.b_wt p • oneErr T (ξ θ (blockPt m L Y p))) θ₀ D (1 * (C₂ * s ^ 2)) := by
    refine envv_jet_comb _ hD (by positivity) (le_of_eq ?_) fun p _ =>
      hone hD hs0 (hs.trans ((min_le_right _ _).trans (min_le_left _ _))) (hξ p)
    rw [← spec.hb_sum]; exact Finset.sum_congr rfl fun p _ => abs_of_nonneg (spec.hb_nonneg p)
  have e1 : ∀ θ, elieL T (φ θ - ∑ p, spec.b_wt p • ξ θ (blockPt m L Y p)) =
      lieElt T (φ θ) - lieElt T (∑ p, spec.b_wt p • ξ θ (blockPt m L Y p)) := fun θ => map_sub (elieL T) _ _
  refine ⟨φ, fun θ => ∑ p, spec.b_wt p • expMat T (ξ θ (blockPt m L Y p)) - expMat T (φ θ), ?_, ?_, ?_⟩
  · refine envv_jet_congr (envv_jet_mono hD le_rfl ?_ (envv_jet_neg (envv_jet_add h1 h2)))
      (Eventually.of_forall fun θ => ?_)
    · have : 0 ≤ C₂ * s ^ 2 := by positivity
      calc C₂ * (C₁ * s) ^ 2 + Ce * (C₁ * s ^ 2) = (C₂ * C₁ ^ 2 + Ce * C₁) * s ^ 2 := by ring
        _ ≤ _ := by linarith
    · beta_reduce
      rw [e1]
      simp only [oneErr, elieL_apply]
      abel
  · refine envv_jet_congr (envv_jet_mono hD le_rfl ?_ (envv_jet_sub h3 (envv_jet_add h1 h2)))
      (Eventually.of_forall fun θ => ?_)
    · refine le_of_eq ?_; ring
    · beta_reduce
      have h5 : ∑ p, spec.b_wt p • oneErr T (ξ θ (blockPt m L Y p)) =
          ∑ p, spec.b_wt p • expMat T (ξ θ (blockPt m L Y p)) - 1 -
            lieElt T (∑ p, spec.b_wt p • ξ θ (blockPt m L Y p)) := by
        have h6 : lieElt T (∑ p, spec.b_wt p • ξ θ (blockPt m L Y p)) =
            ∑ p, spec.b_wt p • elieL T (ξ θ (blockPt m L Y p)) := by
          rw [← elieL_apply, map_sum]
          exact Finset.sum_congr rfl fun p _ => map_smul _ _ _
        rw [h6]
        simp only [oneErr, smul_sub, Finset.sum_sub_distrib]
        rw [← Finset.sum_smul, spec.hb_sum, one_smul]
      rw [e1, h5]
      simp only [oneErr, elieL_apply]
      abel
  · filter_upwards [hev, hw.mean_mat hT spec hY] with θ h5 h6
    obtain ⟨h7, h8⟩ := h5
    have h9 : M.ρ (spec.proj (blockMatrixMean M spec (readTorusBlock m L Y (q θ)))) = expMat T (φ θ) * M.ρ (V θ Y) := by
      rw [h6, envv_proj_shift spec _ h7, h8]
    refine ⟨⟨V θ Y, ?_⟩, h9, ?_⟩
    · rw [h6]
      set A := ∑ p, spec.b_wt p • expMat T (ξ θ (blockPt m L Y p))
      have h10 : A * M.ρ (V θ Y) - M.ρ (V θ Y) = (A - 1) * M.ρ (V θ Y) := by rw [Matrix.sub_mul, Matrix.one_mul]
      have h11 : (M.ρ (V θ Y)⁻¹)ᴴ = M.ρ (V θ Y) := by
        have h3 := envv_star_mul (M := M) (V θ Y)⁻¹
        calc (M.ρ (V θ Y)⁻¹)ᴴ = (M.ρ (V θ Y)⁻¹)ᴴ * (M.ρ (V θ Y)⁻¹ * M.ρ (V θ Y)) := by
              rw [← map_mul, inv_mul_cancel, map_one, Matrix.mul_one]
          _ = _ := by rw [← Matrix.mul_assoc, h3, Matrix.one_mul]
      rw [h10, ← h11]
      have h12 := envv_frob_unitary (M := M) (V θ Y)⁻¹ (A - 1) (A - 1)
      change frobInner _ _ < _
      rw [h12]; exact h7
    · rw [h9, h6, Matrix.sub_mul]

open scoped Matrix.Norms.Operator in
/-- **Observation rows.** The square of the row minus its affine square is of third order. -/
theorem envv_obs (hT : IsLieFrame M T) {L : ℕ} [NeZero L] (hL : 6 ≤ L) (spec : GroupObsSpec M L)
    (hw : ∀ p, spec.b_wt p = smoothL5BumpWeight L p) : ∃ r₁ C : ℝ, 0 < r₁ ∧ 1 ≤ C ∧
    ∀ {σ : ℝ} (𝒮 : StepModel M L σ), 𝒮.T = T → 𝒮.spec = spec → ∀ {rn : ℕ}, (∀ d : ℝ, 𝒮.cut d ↔ d ≤ (rn : ℝ)) →
    ∀ {m : ℕ} [NeZero m] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : E → TorusConfig M m}
      {q : E → TorusConfig M (m * L)} {ξ : E → TorusSite (m * L) → Fin M.dim → ℝ}
      {y : E → TorusSite m → Fin M.dim → ℝ} {Y₀ : TorusSite m} {ρ : ℕ} {θ₀ : E} {D s : ℝ},
      EnvWin T V q ξ y Y₀ ρ θ₀ D s → 4 * rn + 4 * L ≤ ρ → s ≤ r₁ → cutTail 𝒮.fam.m_op rn L ≤ s ^ 2 →
      ∀ o : ObsRow m, coarseTurn m o.1 o.2 = Y₀ →
      EnvJet (fun θ => frobNormSq (𝒮.resO m (V θ) (q θ) o) -
        ∑ a, (StepModel.linO (M := M) (L := L) m (ξ θ) o a + 𝒮.affO m (V θ) o a) ^ 2) θ₀ D
          (C * opC 𝒮.fam ^ 4 * s ^ 3) := by
  obtain ⟨r₁, C₁, hr₁, hC₁, hcomb⟩ := envv_comb_row hT
  obtain ⟨C₂, hC₂, hsq⟩ := envv_sq_diff hT
  obtain ⟨r₃, C₃, hr₃, hC₃, hmean⟩ := envv_mean_win hT spec
  refine ⟨min (min r₁ r₃) 1, C₂ * (4 * C₁ + C₃ + 1) ^ 2, lt_min (lt_min hr₁ hr₃) one_pos, ?_, ?_⟩
  · have h1 : 1 ≤ (4 * C₁ + C₃ + 1) ^ 2 := one_le_pow₀ (by linarith)
    nlinarith
  intro σ 𝒮 hT' hsp rn hcut m _ E _ _ V q ξ y Y₀ ρ θ₀ D s hwin hρ hs htail o ho
  have hD := hwin.D_nonneg
  have hs0 := hwin.s_pos
  have hs1 : s ≤ 1 := hs.trans (min_le_right _ _)
  have hC := one_le_opC 𝒮.fam
  have hw0 := StepModel.rowWeight_pos.le
  have hw1 := StepModel.rowWeight_le_one
  obtain ⟨hb1, hb2⟩ := 𝒮.envv_cofO_bound m hcut o
  have hY0 : L * torusSiteDist m Y₀ Y₀ + 4 * L ≤ ρ := by rw [torusSiteDist_self]; omega
  obtain ⟨φ, W, hφ, -, hev⟩ := hmean hwin (hs.trans ((min_le_left _ _).trans (min_le_right _ _))) Y₀ hY0
  let Ξ : E → (Fin 4 × TorusSite m) × TorusSite m → Fin M.dim → ℝ := fun _ _ => 0
  let U : E → (Fin 4 × TorusSite m) × TorusSite m → Fin M.dim → ℝ := fun θ k => y θ (StepModel.sitO m o k)
  let av : E → Fin M.dim → ℝ := fun θ => ∑ p, spec.b_wt p • ξ θ (blockPt m L Y₀ p)
  obtain ⟨hR, hℓ⟩ := hcomb (𝒮.cofO m o) (ξ := Ξ) (y := U) (x := θ₀) hD hs0
    (hs.trans ((min_le_left _ _).trans (min_le_left _ _))) hb1 hb2
    (fun k _ => envv_jet_const hD 0 (by rw [norm_zero]; exact hs0.le)) fun k _ => hwin.chart_jet _
  have hav : EnvJet av θ₀ D (1 * s) := by
    refine envv_jet_comb _ hD hs0.le (le_of_eq ?_) fun p _ =>
      hwin.ang_jet _ (blockCorner m L Y₀) (blockOf_corner Y₀) (envv_pt_near hY0 p)
    rw [← spec.hb_sum]; exact Finset.sum_congr rfl fun p _ => abs_of_nonneg (spec.hb_nonneg p)
  -- the row in this form
  let ℓ : E → Fin M.dim → ℝ := fun θ => combTan T (𝒮.cofO m o) (Ξ θ) (U θ) - StepModel.rowWeight • av θ
  let A : E → EMat M.repDim := fun θ => ∑ k, 𝒮.cofO m o k • (expMat T (Ξ θ k) * expMat T (U θ k)) +
    StepModel.rowWeight • (1 - expMat T (φ θ))
  have hrow : ∀ᶠ θ in 𝓝 θ₀, 𝒮.resO m (V θ) (q θ) o = A θ ∧
      ∀ a, StepModel.linO (M := M) (L := L) m (ξ θ) o a + 𝒮.affO m (V θ) o a = ℓ θ a := by
    have h1 : ∀ k, 𝒮.cofO m o k ≠ 0 → ∀ᶠ θ in 𝓝 θ₀,
        M.ρ (V θ (StepModel.sitO m o k)) * (M.ρ (V θ Y₀))ᴴ = expMat T (U θ k) := fun k hk => by
      have hd := 𝒮.envv_sitO_dist m hcut hk
      rw [ho] at hd
      exact hwin.out_mat hT (hd.trans (by omega))
    have h2 := eventually_all.mpr fun k => eventually_imp_distrib_left.mpr (h1 k)
    filter_upwards [h2, hev] with θ hθ h3
    constructor
    · have h4 : -𝒮.wOf m (𝒮.coarseStack m (V θ)) o * (M.ρ (V θ Y₀))ᴴ =
          ∑ k, 𝒮.cofO m o k • (expMat T (Ξ θ k) * expMat T (U θ k)) := by
        rw [𝒮.affO_mat m, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        change ((𝒮.cofO m o k : ℝ) : ℂ) • M.ρ (V θ (StepModel.sitO m o k)) * _ = _
        rw [real_smul_mat, Matrix.smul_mul]
        by_cases hk : 𝒮.cofO m o k = 0
        · rw [hk, zero_smul, zero_smul]
        · rw [hθ k hk]
          change _ = 𝒮.cofO m o k • (expMat T 0 * _)
          rw [expMat_zero, Matrix.one_mul]
      have h5 : M.ρ (𝒮.spec.proj (𝒮.blockMean m (q θ) Y₀)) = expMat T (φ θ) * M.ρ (V θ Y₀) := by
        unfold StepModel.blockMean; rw [hsp]; exact h3.2.1
      unfold StepModel.resO
      rw [ho, h5, sub_eq_add_neg, Matrix.add_mul, h4, real_smul_mat, Matrix.smul_mul, Matrix.sub_mul,
        Matrix.mul_assoc, rho_mul_star, Matrix.mul_one, add_comm]
    · intro a
      rw [𝒮.envv_affO_form m, ho, hT']
      change _ = combTan T (𝒮.cofO m o) (Ξ θ) (U θ) a - StepModel.rowWeight * av θ a
      have h6 : StepModel.linO (M := M) (L := L) m (ξ θ) o a = -(StepModel.rowWeight * av θ a) := by
        unfold StepModel.linO
        rw [ho, torusQ_apply_eq hL m Y₀ fun x => ξ θ x a]
        congr 2
        simp only [av, Finset.sum_apply]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, hw]; rfl
      have h7 : ∑ k, 𝒮.cofO m o k * frobInner (T a) (M.ρ (V θ (StepModel.sitO m o k)) * (M.ρ (V θ Y₀))ᴴ) =
          combTan T (𝒮.cofO m o) (Ξ θ) (U θ) a := by
        unfold combTan
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : 𝒮.cofO m o k = 0
        · rw [hk, zero_mul, zero_mul]
        · rw [hθ k hk]
          change _ = 𝒮.cofO m o k * ((0 : ℝ) + _)
          rw [zero_add]
      rw [h6, h7]; ring
  -- sizes
  set K := opC 𝒮.fam ^ 2 with hK
  have hK1 : 1 ≤ K := one_le_pow₀ hC
  have hτ : 2 * K * cutTail 𝒮.fam.m_op rn L ≤ 2 * K * s ^ 2 := mul_le_mul_of_nonneg_left htail (by linarith)
  have hs2 : s ^ 2 ≤ s := by rw [sq]; exact mul_le_of_le_one_left hs0.le hs1
  have hss : 0 < s ^ 2 := by positivity
  have h1 : EnvJet (fun θ => A θ - lieElt T (ℓ θ)) θ₀ D ((4 * C₁ + C₃ + 1) * K * s ^ 2) := by
    refine envv_jet_congr (envv_jet_mono hD le_rfl ?_ (envv_jet_add hR (envv_jet_smul hD StepModel.rowWeight hφ)))
      (Eventually.of_forall fun θ => ?_)
    · rw [abs_of_nonneg hw0]
      have h2 : StepModel.rowWeight * (C₃ * s ^ 2) ≤ C₃ * K * s ^ 2 := by
        calc _ ≤ 1 * (C₃ * s ^ 2) := mul_le_mul_of_nonneg_right hw1 (by positivity)
          _ ≤ K * (C₃ * s ^ 2) := mul_le_mul_of_nonneg_right hK1 (by positivity)
          _ = _ := by ring
      have h3 : C₁ * (2 * K * s ^ 2 + 2 * K * cutTail 𝒮.fam.m_op rn L) ≤ 4 * C₁ * K * s ^ 2 := by
        calc _ ≤ C₁ * (2 * K * s ^ 2 + 2 * K * s ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          _ = _ := by ring
      have h4 : 0 ≤ K * s ^ 2 := by positivity
      linarith
    · have h2 : lieElt T (ℓ θ) = lieElt T (combTan T (𝒮.cofO m o) (Ξ θ) (U θ)) - StepModel.rowWeight • lieElt T (av θ) := by
        rw [← elieL_apply, ← elieL_apply, ← elieL_apply, ← map_smul, ← map_sub]
      beta_reduce
      rw [h2]
      simp only [A, av, smul_add]
      abel
  have h2 : EnvJet ℓ θ₀ D ((4 * C₁ + C₃ + 1) * K * s) := by
    refine envv_jet_mono hD le_rfl ?_ (envv_jet_sub hℓ (envv_jet_smul hD StepModel.rowWeight hav))
    rw [abs_of_nonneg hw0, one_mul]
    have h3 : C₁ * (2 * K * s + 2 * K * cutTail 𝒮.fam.m_op rn L) ≤ 4 * C₁ * K * s := by
      have h4 : 2 * K * s ^ 2 ≤ 2 * K * s := mul_le_mul_of_nonneg_left hs2 (by linarith)
      calc _ ≤ C₁ * (2 * K * s + 2 * K * s) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = _ := by ring
    have h4 : StepModel.rowWeight * s ≤ K * s := mul_le_mul_of_nonneg_right (hw1.trans hK1) hs0.le
    have h5 : 0 ≤ C₃ * K * s := by positivity
    linarith
  have hfin := hsq hD (mul_le_mul_of_nonneg_left hs2 (by positivity)) h1 h2
  refine envv_jet_congr (envv_jet_mono hD le_rfl (le_of_eq ?_) hfin) ?_
  · rw [hK]; ring
  · filter_upwards [hrow] with θ hθ
    rw [hθ.1]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by rw [hθ.2 a]

open scoped Matrix.Norms.Operator in
/-- **The projection error against the output gradient.** The error is of second order, the gradient of first
order. -/
theorem envv_proj (hT : IsLieFrame M T) {L : ℕ} [NeZero L] (hL : 6 ≤ L) (spec : GroupObsSpec M L)
    (hw : ∀ p, spec.b_wt p = smoothL5BumpWeight L p) : ∃ r₁ C : ℝ, 0 < r₁ ∧ 1 ≤ C ∧
    ∀ {σ : ℝ} (𝒮 : StepModel M L σ), 𝒮.T = T → 𝒮.spec = spec → ∀ {rn : ℕ}, (∀ d : ℝ, 𝒮.cut d ↔ d ≤ (rn : ℝ)) →
    ∀ {m : ℕ} [NeZero m] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : E → TorusConfig M m}
      {q : E → TorusConfig M (m * L)} {ξ : E → TorusSite (m * L) → Fin M.dim → ℝ}
      {y : E → TorusSite m → Fin M.dim → ℝ} {Y₀ : TorusSite m} {ρ : ℕ} {θ₀ : E} {D s : ℝ},
      EnvWin T V q ξ y Y₀ ρ θ₀ D s → 4 * rn + 4 * L ≤ ρ → s ≤ r₁ → cutTail 𝒮.fam.m_op rn L ≤ s ^ 2 →
      ∀ F : CoarseRow m, coarseTurn m F.1 F.2.2 = Y₀ →
      EnvJet (fun θ => frobInner (𝒮.coarseStack m (V θ) F)
        (∑ Y : TorusSite m, (𝒮.kerMc m Y F.2 : ℂ) •
          (((StepModel.rowWeight : ℝ) : ℂ) • 𝒮.projError m (q θ) (coarseTurn m F.1 Y)))) θ₀ D
          (C * opC 𝒮.fam ^ 4 * s ^ 3) := by
  obtain ⟨r₁, C₁, hr₁, hC₁, hcoarse⟩ := envv_coarse_win hT
  obtain ⟨r₂, C₂, hr₂, hC₂, hmean⟩ := envv_mean_win hT spec
  obtain ⟨r₃, C₃, hr₃, hC₃, hexp⟩ := envv_expErr T
  obtain ⟨Cf, hCf, hfrob⟩ := envv_bil_const (frobB M.repDim)
  have n1 := norm_nonneg (1 : EMat M.repDim)
  let Cw : ℝ := 256 * (C₂ * (C₃ + ‖(1 : EMat M.repDim)‖))
  have hCw : 1 ≤ Cw := by
    have h1 : 1 ≤ C₂ * (C₃ + ‖(1 : EMat M.repDim)‖) := one_le_mul_of_one_le_of_one_le hC₂ (by linarith)
    simp only [Cw]; linarith
  refine ⟨min (min r₁ r₂) (min r₃ 1), Cf * (2 * C₁ * Cw), lt_min (lt_min hr₁ hr₂) (lt_min hr₃ one_pos), ?_, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le hCf (one_le_mul_of_one_le_of_one_le (by linarith) hCw)
  intro σ 𝒮 hT' hsp rn hcut m _ E _ _ V q ξ y Y₀ ρ θ₀ D s hwin hρ hs htail F hF
  have hD := hwin.D_nonneg
  have hs0 := hwin.s_pos
  have hs1 : s ≤ 1 := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hC := one_le_opC 𝒮.fam
  have hw0 := StepModel.rowWeight_pos.le
  have hw1 := StepModel.rowWeight_le_one
  obtain ⟨X, hX, hXev⟩ := hcoarse 𝒮 hcut hwin (hs.trans ((min_le_left _ _).trans (min_le_left _ _))) F
    (by rw [hF, torusSiteDist_self]; omega)
  -- the projection errors that are read
  let c : TorusSite m → ℝ := fun Y => 𝒮.kerMc m Y F.2 * StepModel.rowWeight
  have hc : ∑ Y, |c Y| ≤ opC 𝒮.fam := by
    refine (Finset.sum_le_sum fun Y _ => ?_).trans (𝒮.kerX'_row m F.2)
    simp only [c]
    rw [abs_mul, abs_of_nonneg hw0, 𝒮.kerMc_eq]; exact mul_le_of_le_one_right (abs_nonneg _) hw1
  have hnear : ∀ Y, c Y ≠ 0 → L * torusSiteDist m (coarseTurn m F.1 Y) Y₀ + 4 * L ≤ ρ := fun Y hY => by
    have h2 : 𝒮.kerX' m F.2 Y ≠ 0 := fun h0 => hY (by simp only [c, 𝒮.kerMc_eq, h0, zero_mul])
    have h3 := 𝒮.kerX'_supp m hcut h2
    rw [torusL1Dist_eq_cast] at h3
    have h3' : L * torusSiteDist m F.2.2 Y ≤ rn := by exact_mod_cast h3
    have h5 : torusSiteDist m (coarseTurn m F.1 Y) Y₀ = torusSiteDist m F.2.2 Y := by
      rw [← hF]; unfold coarseTurn; rw [torusSiteDist_squareAct, torusSiteDist_symm]
    rw [h5]; omega
  have hex : ∀ Y, ∃ W : E → EMat M.repDim, c Y ≠ 0 → EnvJet W θ₀ D (Cw * s ^ 2) ∧
      ∀ᶠ θ in 𝓝 θ₀, 𝒮.projError m (q θ) (coarseTurn m F.1 Y) * (M.ρ (V θ Y₀))ᴴ = W θ := by
    intro Y
    by_cases hY : c Y = 0
    · exact ⟨0, fun h => absurd hY h⟩
    obtain ⟨φ, W, -, hW, hev⟩ := hmean hwin (hs.trans ((min_le_left _ _).trans (min_le_right _ _))) _ (hnear Y hY)
    refine ⟨fun θ => W θ * expMat T (y θ (coarseTurn m F.1 Y)), fun _ => ⟨?_, ?_⟩⟩
    · have h1 : EnvJet (fun θ => expMat T (y θ (coarseTurn m F.1 Y))) θ₀ D (C₃ * s + ‖(1 : EMat M.repDim)‖) := by
        refine envv_jet_congr (envv_jet_add (hexp hD hs0 (hs.trans ((min_le_right _ _).trans (min_le_left _ _)))
          (hwin.chart_jet (coarseTurn m F.1 Y))) (envv_jet_const hD (1 : EMat M.repDim) le_rfl))
          (Eventually.of_forall fun θ => ?_)
        beta_reduce; abel
      refine envv_jet_mono hD le_rfl ?_ (envv_jet_mul_alg hD hW h1)
      have h2 : C₃ * s ≤ C₃ := mul_le_of_le_one_right (by linarith) hs1
      calc 256 * (C₂ * s ^ 2 * (C₃ * s + ‖(1 : EMat M.repDim)‖)) ≤ 256 * (C₂ * s ^ 2 * (C₃ + ‖(1 : EMat M.repDim)‖)) := by
            gcongr
        _ = _ := by simp only [Cw]; ring
    · filter_upwards [hev, hwin.out_mat hT (Y := coarseTurn m F.1 Y) (by have := hnear Y hY; omega)] with θ h1 h2
      have h3 : 𝒮.projError m (q θ) (coarseTurn m F.1 Y) = W θ * M.ρ (V θ (coarseTurn m F.1 Y)) := by
        unfold StepModel.projError StepModel.blockMean; rw [hsp]; exact h1.2.2
      rw [h3, Matrix.mul_assoc, h2]
  choose W hW using hex
  have hsum : EnvJet (fun θ => ∑ Y, c Y • W Y θ) θ₀ D (opC 𝒮.fam * (Cw * s ^ 2)) :=
    envv_jet_comb c hD (by positivity) hc fun Y hY => (hW Y hY).1
  have hfin := hfrob hD hX hsum
  refine envv_jet_congr (envv_jet_mono hD le_rfl ?_ hfin) ?_
  · have h1 : s + cutTail 𝒮.fam.m_op rn L ≤ 2 * s := by
      have : s ^ 2 ≤ s := by rw [sq]; exact mul_le_of_le_one_left hs0.le hs1
      linarith
    have h2 : opC 𝒮.fam ^ 2 ≤ opC 𝒮.fam ^ 4 := pow_le_pow_right₀ hC (by norm_num)
    have hCw0 : 0 ≤ Cw := by linarith
    have hO := (opC_pos 𝒮.fam).le
    calc Cf * (C₁ * opC 𝒮.fam * (s + cutTail 𝒮.fam.m_op rn L) * (opC 𝒮.fam * (Cw * s ^ 2)))
        ≤ Cf * (C₁ * opC 𝒮.fam * (2 * s) * (opC 𝒮.fam * (Cw * s ^ 2))) := by gcongr
      _ = Cf * (2 * C₁ * Cw) * opC 𝒮.fam ^ 2 * s ^ 3 := by ring
      _ ≤ Cf * (2 * C₁ * Cw) * opC 𝒮.fam ^ 4 * s ^ 3 := by gcongr
  · filter_upwards [hXev, eventually_all.mpr fun Y => eventually_imp_distrib_left.mpr fun hY => (hW Y hY).2] with θ h1 h2
    rw [← envv_frob_unitary (V θ Y₀), h1]
    change frobInner (X θ) _ = frobInner (X θ) _
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [real_smul_mat, real_smul_mat, smul_smul, Matrix.smul_mul]
    change c Y • _ = _
    by_cases hY : c Y = 0
    · rw [hY, zero_smul, zero_smul]
    · rw [h2 Y hY]

/-- In the window the block mean at `Y₀` lies in the tube. -/
theorem envv_tube (hT : IsLieFrame M T) {L : ℕ} [NeZero L] (spec : GroupObsSpec M L) : ∃ r₁ : ℝ, 0 < r₁ ∧
    ∀ {m : ℕ} [NeZero m] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : E → TorusConfig M m}
      {q : E → TorusConfig M (m * L)} {ξ : E → TorusSite (m * L) → Fin M.dim → ℝ}
      {y : E → TorusSite m → Fin M.dim → ℝ} {Y₀ : TorusSite m} {ρ : ℕ} {θ₀ : E} {D s : ℝ},
      EnvWin T V q ξ y Y₀ ρ θ₀ D s → s ≤ r₁ → ∀ Y : TorusSite m, L * torusSiteDist m Y Y₀ + 4 * L ≤ ρ →
      ∀ᶠ θ in 𝓝 θ₀, inObsTube M spec (readTorusBlock m L Y (q θ)) := by
  obtain ⟨r₁, C, hr₁, -, h⟩ := envv_mean_win hT spec
  refine ⟨r₁, hr₁, ?_⟩
  intro m _ E _ _ V q ξ y Y₀ ρ θ₀ D s hw hs Y hY
  obtain ⟨φ, W, -, -, hev⟩ := h hw hs Y hY
  exact hev.mono fun θ hθ => hθ.1

end PCMMassGap
