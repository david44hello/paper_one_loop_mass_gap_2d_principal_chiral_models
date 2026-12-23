-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeLogCurve30B
public import PCMMassGap.Proofs.SectionThreeGasData30B
public import PCMMassGap.Proofs.SectionThreeReserveGeom30B
public import PCMMassGap.Proofs.SectionThreeProjSmoothExtend30B
public import PCMMassGap.Proofs.SectionThreeProjSmoothMin30B
import Mathlib

/-!
# The nearest group element near one matrix

* `projs_double`: if `g₀` is nearest to `A₀` in the tube, then it is nearest to `A₀ + (A₀ - ρ g₀)`, see `projs_extend`.
* `projs_growth`: so the squared distance from `A₀` to `exp(y) g₀` grows at least like `|y|² / 8`.
* `projs_near`: the nearest element is a continuous function in the tube.
* `projs_local`: near `A₀` it is `exp(G A) g₀` with a smooth function `G`, see `projs_argmin`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology ContDiff
open MeasureTheory Classical LogCurve Filter

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ### 1. The Euclidean space of matrices -/

/-- Entries of a matrix as a Euclidean vector. -/
noncomputable def matVec {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : EuclideanSpace ℂ (Fin N × Fin N) :=
  WithLp.toLp 2 fun p => A p.1 p.2

lemma matVec_sub {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) : matVec (A - B) = matVec A - matVec B := rfl

lemma matVec_add {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) : matVec (A + B) = matVec A + matVec B := rfl

lemma matVec_surj {N : ℕ} : Function.Surjective (matVec (N := N)) := fun x =>
  ⟨Matrix.of fun i j => x (i, j), rfl⟩

lemma norm_matVec {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : ‖matVec A‖ = fnorm A := by
  unfold fnorm
  rw [EuclideanSpace.norm_eq, frobNormSq_eq_sum_normSq, Fintype.sum_prod_type, Finset.sum_comm]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [Complex.normSq_eq_norm_sq]; rfl

lemma continuous_matVec {N : ℕ} : Continuous (matVec (N := N)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => continuous_id.matrix_elem p.1 p.2)

lemma continuous_fnorm {N : ℕ} : Continuous fun A : Matrix (Fin N) (Fin N) ℂ => fnorm A := by
  simp only [← norm_matVec]; exact continuous_matVec.norm

lemma fnorm_sq_le {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ} : fnorm A ≤ fnorm B ↔ frobNormSq A ≤ frobNormSq B :=
  Real.sqrt_le_sqrt_iff (frobNormSq_nonneg_def B)

/-- The squared Frobenius norm is a smooth function of the matrix. -/
lemma contDiff_frobNormSq {N : ℕ} : ContDiff ℝ ω fun A : Matrix (Fin N) (Fin N) ℂ => frobNormSq A := by
  have h1 : (fun A : Matrix (Fin N) (Fin N) ℂ => frobNormSq A) =
      fun A => ∑ i : Fin N, ∑ j : Fin N, ((A j i).re * (A j i).re + (A j i).im * (A j i).im) := by
    funext A
    rw [frobNormSq_eq_sum_normSq]
    rfl
  let re (j i : Fin N) : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A => (A j i).re, map_add' := fun _ _ => rfl, map_smul' := fun c A => by simp }
  let im (j i : Fin N) : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A => (A j i).im, map_add' := fun _ _ => rfl, map_smul' := fun c A => by simp }
  rw [h1]
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    ((re j i).contDiff.mul (re j i).contDiff).add ((im j i).contDiff.mul (im j i).contDiff)

/-- The parallelogram identity in the form that is used here. -/
lemma projs_parallel {N : ℕ} (A G X : Matrix (Fin N) (Fin N) ℂ) : frobNormSq (A - X) =
    1 / 2 * frobNormSq (G - X) + 1 / 2 * frobNormSq (A + (A - G) - X) - frobNormSq (A - G) := by
  have h2 : ∀ B C : Matrix (Fin N) (Fin N) ℂ,
      frobNormSq (B + C) = frobNormSq B + 2 * frobInner B C + frobNormSq C := fun B C => by
    change frobInner (B + C) (B + C) = frobInner B B + 2 * frobInner B C + frobInner C C
    rw [frobInner_add_right_t, frobInner_comm_t (B + C) B, frobInner_comm_t (B + C) C, frobInner_add_right_t,
      frobInner_add_right_t, frobInner_comm_t C B]
    ring
  have e1 : A - X = (G - X) + (A - G) := by abel
  have e2 : A + (A - G) - X = ((G - X) + (A - G)) + (A - G) := by abel
  rw [e2, h2, ← e1]
  have h3 : frobInner (A - X) (A - G) = frobInner (G - X) (A - G) + frobNormSq (A - G) := by
    rw [e1, frobInner_comm_t, frobInner_add_right_t, frobInner_comm_t]; rfl
  have h4 := h2 (G - X) (A - G)
  rw [← e1] at h4
  rw [h3]
  linarith

/-! ### 2. Nearest elements in the tube -/

variable {M : PCMGroupRep}

/-- The image of the group in the Euclidean space. -/
def grpSet (M : PCMGroupRep) : Set (EuclideanSpace ℂ (Fin M.repDim × Fin M.repDim)) :=
  Set.range fun g : M.G => matVec (M.ρ g)

lemma isCompact_grpSet (M : PCMGroupRep) : IsCompact (grpSet M) :=
  isCompact_range (continuous_matVec.comp M.ρ_continuous)

/-- `g₀` is a nearest group element of `A`. -/
def IsNear (A : Mat M) (g₀ : M.G) : Prop := ∀ g : M.G, fnorm (A - M.ρ g₀) ≤ fnorm (A - M.ρ g)

/-- Below the distance `ρ₀` from the group there is only one nearest element. -/
def NearUniq (M : PCMGroupRep) (ρ₀ : ℝ) : Prop :=
  ∀ A : Mat M, (∃ g : M.G, fnorm (A - M.ρ g) < ρ₀) → ∀ g₁ g₂ : M.G, IsNear A g₁ → IsNear A g₂ → g₁ = g₂

lemma nearUniq_max (hM : IsSimpleNonAbelianModel M) : NearUniq M (generalTubeMaxRadius M hM) := by
  intro A ⟨g, hg⟩ g₁ g₂ h₁ h₂
  refine (Classical.choose_spec (exists_unique_nearest_tube_radius M hM)).2 A ⟨g, ?_⟩ g₁ g₂
    (fun g => fnorm_sq_le.mp (h₁ g)) fun g => fnorm_sq_le.mp (h₂ g)
  rw [← fnorm_sq]
  exact pow_lt_pow_left₀ hg (fnorm_nonneg _) two_ne_zero

lemma projs_double {ρ₀ : ℝ} (hu : NearUniq M ρ₀) {A : Mat M} {g₀ : M.G} (hn : IsNear A g₀)
    (h2 : 2 * fnorm (A - M.ρ g₀) < ρ₀) (g : M.G) :
    2 * fnorm (A - M.ρ g₀) ≤ fnorm (A + (A - M.ρ g₀) - M.ρ g) := by
  have hK : UniqueNear (grpSet M) ρ₀ := by
    rintro x ⟨_, ⟨g, rfl⟩, hg⟩ _ ⟨g₁, rfl⟩ _ ⟨g₂, rfl⟩ h₁ h₂
    obtain ⟨B, rfl⟩ := matVec_surj x
    simp only [← matVec_sub, norm_matVec] at hg h₁ h₂
    rw [hu B ⟨g, hg⟩ g₁ g₂ (fun g => by simpa only [← matVec_sub, norm_matVec] using h₁ _ ⟨g, rfl⟩)
      fun g => by simpa only [← matVec_sub, norm_matVec] using h₂ _ ⟨g, rfl⟩]
  have h3 := projs_extend (isCompact_grpSet M) hK (a := matVec A) (p := matVec (M.ρ g₀)) ⟨g₀, rfl⟩
    (by rintro _ ⟨g, rfl⟩; simpa only [← matVec_sub, norm_matVec] using hn g)
    (by simpa only [← matVec_sub, norm_matVec] using h2) _ ⟨g, rfl⟩
  simpa only [← matVec_sub, ← matVec_add, norm_matVec] using h3

/-- Nearest elements move continuously. -/
lemma projs_near {ρ₀ : ℝ} (hu : NearUniq M ρ₀) {A₀ : Mat M} {g₀ : M.G} (hn : IsNear A₀ g₀)
    (h1 : fnorm (A₀ - M.ρ g₀) < ρ₀) {U : Set M.G} (hU : U ∈ 𝓝 g₀) :
    ∀ᶠ A in 𝓝 A₀, ∀ g : M.G, IsNear A g → g ∈ U := by
  have := M.compact
  obtain ⟨V, hVU, hV, hgV⟩ := mem_nhds_iff.mp hU
  have hc : Continuous fun g : M.G => fnorm (A₀ - M.ρ g) :=
    continuous_fnorm.comp (continuous_const.sub M.ρ_continuous)
  obtain ⟨ε, hε, hgap⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ g ∉ V, fnorm (A₀ - M.ρ g₀) + ε ≤ fnorm (A₀ - M.ρ g) := by
    rcases (Vᶜ).eq_empty_or_nonempty with h0 | hne
    · exact ⟨1, one_pos, fun g hg => (Set.eq_empty_iff_forall_notMem.mp h0 g hg).elim⟩
    · obtain ⟨g₁, hg₁, hmin⟩ := (hV.isClosed_compl.isCompact).exists_isMinOn hne hc.continuousOn
      have h2 : fnorm (A₀ - M.ρ g₀) < fnorm (A₀ - M.ρ g₁) := by
        refine lt_of_le_of_ne (hn g₁) fun h => hg₁ ?_
        have h3 : IsNear A₀ g₁ := fun g => h ▸ hn g
        rwa [hu A₀ ⟨g₀, h1⟩ g₁ g₀ h3 hn]
      exact ⟨_, sub_pos.mpr h2, fun g hg => by
        have h4 : fnorm (A₀ - M.ρ g₁) ≤ fnorm (A₀ - M.ρ g) := hmin hg
        linarith⟩
  have h2 : ∀ᶠ A in 𝓝 A₀, fnorm (A - A₀) < ε / 2 := by
    have h3 : Continuous fun A : Mat M => fnorm (A - A₀) := continuous_fnorm.comp (continuous_id.sub continuous_const)
    refine h3.continuousAt.eventually_lt continuousAt_const ?_
    rw [sub_self, fnorm_zero]; exact half_pos hε
  filter_upwards [h2] with A hA g hg
  by_contra hgU
  have h3 := hgap g fun h => hgU (hVU h)
  have h4 : fnorm (A₀ - M.ρ g) ≤ fnorm (A₀ - A) + fnorm (A - M.ρ g) := by
    calc fnorm (A₀ - M.ρ g) = fnorm ((A₀ - A) + (A - M.ρ g)) := by congr 1; abel
      _ ≤ _ := fnorm_add_le _ _
  have h5 : fnorm (A - M.ρ g₀) ≤ fnorm (A - A₀) + fnorm (A₀ - M.ρ g₀) := by
    calc fnorm (A - M.ρ g₀) = fnorm ((A - A₀) + (A₀ - M.ρ g₀)) := by congr 1; abel
      _ ≤ _ := fnorm_add_le _ _
  rw [fnorm_sub_comm A₀ A] at h4
  linarith [hg g₀]

/-! ### 3. The smooth local formula -/

variable {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-- Squared distance from `A` to `exp(y) g₀`. -/
noncomputable def projsH (T : Fin M.dim → Mat M) (g₀ : M.G) (p : Mat M × (Fin M.dim → ℝ)) : ℝ :=
  frobNormSq (p.1 - NormedSpace.exp (lieL T p.2) * M.ρ g₀)

lemma contDiff_projsH (g₀ : M.G) : ContDiff ℝ ω (projsH T g₀) :=
  contDiff_frobNormSq.comp (contDiff_fst.sub
    ((contDiff_expMat.comp ((lieL T).contDiff.comp contDiff_snd)).mul contDiff_const))

lemma projsH_eq (hT : IsLieFrame M T) (g₀ : M.G) (A : Mat M) (y : Fin M.dim → ℝ) :
    projsH T g₀ (A, y) = frobNormSq (A - M.ρ (expG M T y * g₀)) := by
  unfold projsH; rw [map_mul, rho_expG hT]

lemma norm_coordL_le (hT : IsLieFrame M T) (X : Mat M) : ‖coordL T X‖ ≤ fnorm X := by
  refine (pi_norm_le_iff_of_nonneg (fnorm_nonneg X)).mpr fun a => ?_
  rw [coordL_apply, Real.norm_eq_abs]
  refine (abs_frobInner_le _ _).trans (le_of_eq ?_)
  have h1 : fnorm (T a) = 1 := by
    unfold fnorm
    rw [show frobNormSq (T a) = frobInner (T a) (T a) from rfl, hT.orth, ite_eq_left rfl, Real.sqrt_one]
  rw [h1, one_mul]

lemma projs_growth (hT : IsLieFrame M T) {A₀ : Mat M} {g₀ : M.G}
    (hd : ∀ g : M.G, 2 * fnorm (A₀ - M.ρ g₀) ≤ fnorm (A₀ + (A₀ - M.ρ g₀) - M.ρ g)) :
    ∀ᶠ y in 𝓝 (0 : Fin M.dim → ℝ), projsH T g₀ (A₀, 0) + 1 / 8 * ‖y‖ ^ 2 ≤ projsH T g₀ (A₀, y) := by
  have h0 : expCoord T 0 = 0 := by unfold expCoord; rw [map_zero, NormedSpace.exp_zero, sub_self, map_zero]
  have h1 := (hasFDerivAt_iff_isLittleO_nhds_zero.mp (hasFDerivAt_expCoord hT)).bound (c := 1 / 2) (by norm_num)
  filter_upwards [h1] with y hy
  simp only [zero_add, h0, sub_zero] at hy
  have h2 : ‖y‖ ≤ 2 * ‖expCoord T y‖ := by
    have h3 : ‖y‖ ≤ ‖expCoord T y‖ + ‖expCoord T y - y‖ := by
      calc ‖y‖ = ‖expCoord T y - (expCoord T y - y)‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    have h4 : ‖expCoord T y - y‖ ≤ 1 / 2 * ‖y‖ := hy
    linarith
  have h3 : ‖expCoord T y‖ ≤ fnorm (NormedSpace.exp (lieL T y) - 1 : Mat M) := norm_coordL_le hT _
  have h4 : frobNormSq (M.ρ g₀ - M.ρ (expG M T y * g₀)) = fnorm (NormedSpace.exp (lieL T y) - 1 : Mat M) ^ 2 := by
    have h5 := fnorm_rho_sub M g₀ (expG M T y * g₀)
    have h6 := fnorm_rho_sub M (expG M T y) 1
    rw [fnorm_sq, ← rho_expG hT, ← map_one M.ρ, ← fnorm_sq, ← fnorm_sq, h5, h6, chordDist_symm_def]
    congr 1
    have := chordDist_mul_right M (expG M T y) 1 g₀
    rwa [one_mul] at this
  rw [projsH_eq hT, projsH_eq hT, expG_zero, one_mul, projs_parallel A₀ (M.ρ g₀) (M.ρ (expG M T y * g₀)), h4]
  have h5 : 4 * frobNormSq (A₀ - M.ρ g₀) ≤ frobNormSq (A₀ + (A₀ - M.ρ g₀) - M.ρ (expG M T y * g₀)) := by
    have h6 := pow_le_pow_left₀ (by have := fnorm_nonneg (A₀ - M.ρ g₀); positivity) (hd (expG M T y * g₀)) 2
    rw [mul_pow, fnorm_sq, fnorm_sq] at h6
    linarith
  have h6 : ‖y‖ ^ 2 ≤ 4 * fnorm (NormedSpace.exp (lieL T y) - 1 : Mat M) ^ 2 := by
    have h7 := pow_le_pow_left₀ (norm_nonneg y) (h2.trans (mul_le_mul_of_nonneg_left h3 (by norm_num))) 2
    linarith [h7, mul_pow (2 : ℝ) (fnorm (NormedSpace.exp (lieL T y) - 1 : Mat M)) 2]
  linarith

/-- **The nearest element near one matrix.** -/
theorem projs_local (hT : IsLieFrame M T) {ρ₀ : ℝ} (hu : NearUniq M ρ₀) {A₀ : Mat M} {g₀ : M.G}
    (hn : IsNear A₀ g₀) (h2 : 2 * fnorm (A₀ - M.ρ g₀) < ρ₀) :
    ∃ G : Mat M → (Fin M.dim → ℝ), ContDiffAt ℝ 8 G A₀ ∧ G A₀ = 0 ∧
      ∀ᶠ A in 𝓝 A₀, ∀ g : M.G, IsNear A g → g = expG M T (G A) * g₀ := by
  obtain ⟨ch⟩ := exists_lieChart hT
  obtain ⟨G, hG, hG0, hev⟩ := projs_argmin (contDiff_projsH (T := T) g₀) (by norm_num : (0 : ℝ) < 1 / 8)
    (projs_growth hT (projs_double hu hn h2))
  refine ⟨G, hG, hG0, ?_⟩
  obtain ⟨UA, hUA, Uy, hUy, hprod⟩ := mem_nhds_prod_iff.mp hev
  have hpsi1 : ch.psi 1 = 0 := by
    have h1 := (ch.psi_exp 0 (Metric.mem_ball_self ch.r₀_pos)).2
    rwa [expG_zero] at h1
  have hW : {g : M.G | g * g₀⁻¹ ∈ ch.W₀ ∧ ch.psi (g * g₀⁻¹) ∈ Uy} ∈ 𝓝 g₀ := by
    have h1 : Tendsto (fun g : M.G => g * g₀⁻¹) (𝓝 g₀) (𝓝 1) := by
      have h3 : Continuous fun g : M.G => g * g₀⁻¹ := continuous_id.mul continuous_const
      simpa using h3.tendsto g₀
    have h3 : ch.W₀ ∈ 𝓝 (1 : M.G) := ch.W₀_open.mem_nhds ch.one_mem
    have h4 : Tendsto ch.psi (𝓝 1) (𝓝 0) := by
      have h5 := ch.psi_cont.continuousAt h3
      rwa [ContinuousAt, hpsi1] at h5
    exact (h1.eventually h3).and ((h4.comp h1).eventually hUy)
  have h1 : fnorm (A₀ - M.ρ g₀) < ρ₀ := by have := fnorm_nonneg (A₀ - M.ρ g₀); linarith
  filter_upwards [projs_near hu hn h1 hW, hUA] with A hA hAU g hg
  obtain ⟨hgW, hgU⟩ := hA g hg
  have hexp : expG M T (ch.psi (g * g₀⁻¹)) * g₀ = g := by
    rw [(ch.exp_psi _ hgW).2, inv_mul_cancel_right]
  have hmin : IsLocalMin (fun y => projsH T g₀ (A, y)) (ch.psi (g * g₀⁻¹)) :=
    Eventually.of_forall fun y => by
      change projsH T g₀ (A, ch.psi (g * g₀⁻¹)) ≤ projsH T g₀ (A, y)
      rw [projsH_eq hT, projsH_eq hT, hexp]
      exact fnorm_sq_le.mp (hg _)
  have h3 : G A = ch.psi (g * g₀⁻¹) := hprod (Set.mk_mem_prod hAU hgU) hmin
  rw [h3, hexp]

end PCMMassGap
