-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvVertexMat30B
import Mathlib

/-!
# Section 3, the gas of one step: a fine row against its affine square

`v1.tex` lines 988-993 and 1067-1070.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical Filter

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-! ### 1. Spins of the window as matrices -/

lemma rho_mul_star (g : M.G) : M.ρ g * (M.ρ g)ᴴ = 1 := mul_rho_conjTranspose_oc M g

section Window

variable {m L : ℕ} [NeZero m] [NeZero L] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : E → TorusConfig M m} {q : E → TorusConfig M (m * L)} {ξ : E → TorusSite (m * L) → Fin M.dim → ℝ}
  {y : E → TorusSite m → Fin M.dim → ℝ} {Y₀ : TorusSite m} {ρ : ℕ} {θ₀ : E} {D s : ℝ}

/-- An output spin of the window against the spin at the center. -/
lemma EnvWin.out_mat (hT : IsLieFrame M T) (h : EnvWin T V q ξ y Y₀ ρ θ₀ D s) {Y : TorusSite m}
    (hY : L * torusSiteDist m Y Y₀ ≤ ρ) :
    ∀ᶠ θ in 𝓝 θ₀, M.ρ (V θ Y) * (M.ρ (V θ Y₀))ᴴ = expMat T (y θ Y) := by
  filter_upwards [h.chart Y hY] with θ hθ
  rw [hθ, map_mul, Matrix.mul_assoc, rho_mul_star, Matrix.mul_one, hT.rho_expG_eq]

/-- A fine spin of the window against the output spin at the center. -/
lemma EnvWin.fine_mat (hT : IsLieFrame M T) (h : EnvWin T V q ξ y Y₀ ρ θ₀ D s) {x z : TorusSite (m * L)}
    (hz : blockOfFine m L z = Y₀) (hx : torusSiteDist (m * L) z x + 2 * L ≤ ρ) :
    ∀ᶠ θ in 𝓝 θ₀, M.ρ (q θ x) * (M.ρ (V θ Y₀))ᴴ = expMat T (ξ θ x) * expMat T (y θ (blockOfFine m L x)) := by
  have h1 : L * torusSiteDist m (blockOfFine m L x) Y₀ ≤ ρ := by
    have h2 := envv_block_dist x z
    rw [hz, torusSiteDist_symm (m * L) x z] at h2
    exact h2.trans hx
  filter_upwards [h.spin x z hz (by omega), h.out_mat hT h1] with θ h3 h4
  rw [h3, map_mul, Matrix.mul_assoc, h4, hT.rho_expG_eq]

end Window

/-! ### 2. Fine rows -/

namespace StepModel

variable {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m]

/-- The matrices that a fine row combines. -/
noncomputable def matF (V : TorusConfig M m) (q : TorusConfig M (m * L)) (f : FineRow m L) :
    TorusSite (m * L) ⊕ (Fin 4 × TorusSite m) × TorusSite m → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
  Sum.elim (fun x => M.ρ (q (fineTurn m L f.1 x))) (fun p => M.ρ (V (coarseTurn m f.1 p.2)))

lemma envv_resF_form (V : TorusConfig M m) (q : TorusConfig M (m * L)) (f : FineRow m L) :
    𝒮.resF m V q f = ∑ k, 𝒮.cofF m f k • (matF m V q f k * (M.ρ (V (refF m f)))ᴴ) := by
  have h2 : ∑ p : (Fin 4 × TorusSite m) × TorusSite m,
      -(rowWeight * (𝒮.kerMf m f.2 p.1 * 𝒮.kerX' m p.1 p.2)) • M.ρ (V (coarseTurn m f.1 p.2)) =
      ∑ E, ∑ Z, -(rowWeight * (𝒮.kerMf m f.2 E * 𝒮.kerX' m E Z)) • M.ρ (V (coarseTurn m f.1 Z)) :=
    Fintype.sum_prod_type _
  have h1 : 𝒮.fineStack m q f - 𝒮.nuOf m (𝒮.coarseStack m V) f = ∑ k, 𝒮.cofF m f k • matF m V q f k := by
    rw [Fintype.sum_sum_type]
    simp only [cofF, matF, Sum.elim_inl, Sum.elim_inr]
    rw [h2, sub_eq_add_neg]
    congr 1
    · simp only [fineStack, Finset.smul_sum, real_smul_mat, smul_smul]
    · simp only [nuOf, coarseStack, Finset.smul_sum, real_smul_mat, smul_smul, neg_smul, Finset.sum_neg_distrib]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun Z _ => ?_)
      congr 1; ring
  unfold resF
  rw [h1, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => Matrix.smul_mul _ _ _

end StepModel

open scoped Matrix.Norms.Operator in
/-- **Fine rows.** The square of the row minus its affine square is of third order: one factor is of second order,
the other one of first order. -/
theorem envv_fine (hT : IsLieFrame M T) : ∃ r₁ C : ℝ, 0 < r₁ ∧ 1 ≤ C ∧
    ∀ {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ), 𝒮.T = T → ∀ {rn : ℕ}, (∀ d : ℝ, 𝒮.cut d ↔ d ≤ (rn : ℝ)) →
    ∀ {m : ℕ} [NeZero m] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : E → TorusConfig M m}
      {q : E → TorusConfig M (m * L)} {ξ : E → TorusSite (m * L) → Fin M.dim → ℝ}
      {y : E → TorusSite m → Fin M.dim → ℝ} {Y₀ : TorusSite m} {ρ : ℕ} {θ₀ : E} {D s : ℝ},
      EnvWin T V q ξ y Y₀ ρ θ₀ D s → 4 * rn + 4 * L ≤ ρ → s ≤ r₁ → cutTail 𝒮.fam.m_op rn L ≤ s ^ 2 →
      ∀ f : FineRow m L, StepModel.refF m f = Y₀ →
      EnvJet (fun θ => frobNormSq (𝒮.resF m (V θ) (q θ) f) -
        ∑ a, (𝒮.linF m (ξ θ) f a + 𝒮.affF m (V θ) f a) ^ 2) θ₀ D (C * opC 𝒮.fam ^ 4 * s ^ 3) := by
  obtain ⟨r₁, C₁, hr₁, hC₁, hcomb⟩ := envv_comb_row hT
  obtain ⟨C₂, hC₂, hsq⟩ := envv_sq_diff hT
  refine ⟨min r₁ 1, C₂ * (4 * C₁) ^ 2, lt_min hr₁ one_pos, ?_, ?_⟩
  · have h1 : 1 ≤ (4 * C₁) ^ 2 := one_le_pow₀ (by linarith)
    nlinarith
  intro L _ σ 𝒮 hT' rn hcut m _ E _ _ V q ξ y Y₀ ρ θ₀ D s hw hρ hs htail f hf
  have hD := hw.D_nonneg
  have hs0 := hw.s_pos
  have hs1 : s ≤ 1 := hs.trans (min_le_right _ _)
  have hC := one_le_opC 𝒮.fam
  obtain ⟨hb1, hb2⟩ := 𝒮.envv_cofF_bound m hcut f
  -- the angles and coordinates of the row
  let Ξ : E → TorusSite (m * L) ⊕ (Fin 4 × TorusSite m) × TorusSite m → Fin M.dim → ℝ := fun θ =>
    Sum.elim (fun x => ξ θ (fineTurn m L f.1 x)) fun _ => 0
  let U : E → TorusSite (m * L) ⊕ (Fin 4 × TorusSite m) × TorusSite m → Fin M.dim → ℝ := fun θ k =>
    y θ (StepModel.sitF m L f k)
  have hnear : ∀ x, 𝒮.cofF m f (.inl x) ≠ 0 →
      torusSiteDist (m * L) (fineTurn m L f.1 f.2.2) (fineTurn m L f.1 x) ≤ rn := fun x hx => by
    have h3 : 𝒮.kerX m f.2 x ≠ 0 := fun h0 => hx (by simp only [StepModel.cofF, Sum.elim_inl, h0, mul_zero])
    have h4 := 𝒮.kerX_supp m hcut h3
    rw [torusL1Dist_eq_cast] at h4
    unfold fineTurn
    rw [torusSiteDist_squareAct]
    exact_mod_cast h4
  have hΞ : ∀ k, 𝒮.cofF m f k ≠ 0 → EnvJet (fun θ => Ξ θ k) θ₀ D s := by
    rintro (x | p) hk
    · exact hw.ang_jet _ _ hf ((hnear x hk).trans (by omega))
    · exact envv_jet_const hD 0 (by rw [norm_zero]; exact hs0.le)
  obtain ⟨hR, hℓ⟩ := hcomb (𝒮.cofF m f) (ξ := Ξ) (y := U) (x := θ₀) hD hs0 (hs.trans (min_le_left _ _)) hb1 hb2 hΞ
    fun k _ => hw.chart_jet _
  -- the row and its tangent coordinates in this form
  have hrow : ∀ᶠ θ in 𝓝 θ₀, 𝒮.resF m (V θ) (q θ) f =
      ∑ k, 𝒮.cofF m f k • (expMat T (Ξ θ k) * expMat T (U θ k)) ∧
      ∀ a, 𝒮.linF m (ξ θ) f a + 𝒮.affF m (V θ) f a = combTan T (𝒮.cofF m f) (Ξ θ) (U θ) a := by
    have h1 : ∀ k, 𝒮.cofF m f k ≠ 0 → ∀ᶠ θ in 𝓝 θ₀,
        StepModel.matF m (V θ) (q θ) f k * (M.ρ (V θ Y₀))ᴴ = expMat T (Ξ θ k) * expMat T (U θ k) ∧
        M.ρ (V θ (StepModel.sitF m L f k)) * (M.ρ (V θ Y₀))ᴴ = expMat T (U θ k) := by
      intro k hk
      have hd := 𝒮.envv_sitF_dist m hcut hk
      rw [hf] at hd
      have h2 := hw.out_mat hT (hd.trans (by omega))
      rcases k with x | p
      · filter_upwards [hw.fine_mat hT hf (x := fineTurn m L f.1 x) (by have := hnear x hk; omega), h2] with θ h3 h4
        exact ⟨h3, h4⟩
      · filter_upwards [h2] with θ h4
        refine ⟨?_, h4⟩
        change _ = expMat T 0 * _
        rw [expMat_zero, Matrix.one_mul]
        exact h4
    have h2 := eventually_all.mpr fun k => eventually_imp_distrib_left.mpr (h1 k)
    filter_upwards [h2] with θ hθ
    constructor
    · rw [𝒮.envv_resF_form m, hf]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : 𝒮.cofF m f k = 0
      · rw [hk, zero_smul, zero_smul]
      · rw [(hθ k hk).1]
    · intro a
      rw [𝒮.envv_affF_form m, hf, hT']
      unfold combTan
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Fintype.sum_sum_type]
        simp only [StepModel.cofF, Ξ, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
          add_zero]
        unfold StepModel.linF
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
      · refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : 𝒮.cofF m f k = 0
        · rw [hk, zero_mul, zero_mul]
        · rw [(hθ k hk).2]
  -- sizes
  set K := opC 𝒮.fam ^ 2 with hK
  have hK1 : 1 ≤ K := one_le_pow₀ hC
  have hτ : 2 * K * cutTail 𝒮.fam.m_op rn L ≤ 2 * K * s ^ 2 := mul_le_mul_of_nonneg_left htail (by linarith)
  have hs2 : s ^ 2 ≤ s := by rw [sq]; exact mul_le_of_le_one_left hs0.le hs1
  have e2 : C₁ * (2 * K * s ^ 2 + 2 * K * cutTail 𝒮.fam.m_op rn L) ≤ 4 * C₁ * K * s ^ 2 := by
    calc _ ≤ C₁ * (2 * K * s ^ 2 + 2 * K * s ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = _ := by ring
  have e1 : C₁ * (2 * K * s + 2 * K * cutTail 𝒮.fam.m_op rn L) ≤ 4 * C₁ * K * s := by
    have h3 : 2 * K * s ^ 2 ≤ 2 * K * s := mul_le_mul_of_nonneg_left hs2 (by linarith)
    calc _ ≤ C₁ * (2 * K * s + 2 * K * s) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = _ := by ring
  have hfin := hsq (A := fun θ => ∑ k, 𝒮.cofF m f k • (expMat T (Ξ θ k) * expMat T (U θ k)))
    (ℓ := fun θ => combTan T (𝒮.cofF m f) (Ξ θ) (U θ)) hD
    (mul_le_mul_of_nonneg_left hs2 (by positivity)) (envv_jet_mono hD le_rfl e2 hR) (envv_jet_mono hD le_rfl e1 hℓ)
  refine envv_jet_congr (envv_jet_mono hD le_rfl (le_of_eq ?_) hfin) ?_
  · rw [hK]; ring
  · filter_upwards [hrow] with θ hθ
    rw [hθ.1]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by rw [hθ.2 a]

end PCMMassGap
