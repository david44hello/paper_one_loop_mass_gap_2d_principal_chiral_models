-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSpinsRow30B
import Mathlib

/-!
# Section 3, the gas of one step: short range combinations along moved spins

`ShortRow.along`: size and eight derivatives of a short range combination of spins.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ContDiff
open Classical
open Extract (sandwich dirL)

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-- Precomposition with a linear map. -/
lemma spin_comp_linear {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {g : F → G} (J : E →L[ℝ] F) {x : E}
    (hg : ContDiffAt ℝ 8 g (J x)) {i : ℕ} (hi : i ≤ 8) :
    ‖iteratedFDeriv ℝ i (g ∘ J) x‖ ≤ ‖iteratedFDeriv ℝ i g (J x)‖ * ‖J‖ ^ i := by
  rw [iteratedFDeriv_comp_linear_at J hg hi]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The vector of the sandwiches with a fixed matrix. -/
noncomputable def spinSand (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (U : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (p : Extract.Two M) : Fin M.dim → ℝ :=
  fun a => sandwich T (T a) U p

lemma contDiff_spinSand (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (U : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : ContDiff ℝ 8 (spinSand (M := M) T U) :=
  contDiff_pi.mpr fun a => (Extract.contDiff_sandwich T (T a) U).of_le le_top

lemma spinSand_sum (U : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    spinSand (M := M) T U = fun p => ∑ k, Extract.coordMat U k • spinSand T (Extract.unitMat _ k) p := by
  funext p a
  rw [Finset.sum_apply]
  exact Extract.sandwich_sum (T a) U p

/-- The ratio of two moved spins, in the coordinates of the frame. -/
noncomputable def ratioVec (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (u v : M.G) : Fin M.dim → ℝ :=
  fun a => frobInner (T a) (M.ρ u * (M.ρ v)ᴴ)

lemma spin_inner_sub {N : ℕ} (B X Y : Matrix (Fin N) (Fin N) ℂ) :
    frobInner B (X - Y) = frobInner B X - frobInner B Y := (Extract.pairL B).map_sub X Y

/-- The ratio of two spins differs from the identity by their chord. -/
lemma abs_ratio_sub_le (hT : IsLieFrame M T) (a : Fin M.dim) (u v : M.G) :
    |frobInner (T a) (M.ρ u * (M.ρ v)ᴴ) - frobInner (T a) 1| ≤ M.chordDist u v := by
  have h1 := Extract.abs_rel_le_chord (M := M) (T a) (1, 0) (fun z => if z = (0, 0) then v else u)
  have h2 : Real.sqrt (frobNormSq (T a)) = 1 := fnorm_frame hT a
  unfold Extract.rel at h1
  rw [h2, one_mul, spin_inner_sub] at h1
  simpa using h1

lemma ratioVec_move (hT : IsLieFrame M T) {S : Type*} {r : ℕ} (v : Fin r → S → Fin M.dim → ℝ) (q : S → M.G)
    (x y : S) : (fun θ => ratioVec T (moveCfg M T v θ q x) (moveCfg M T v θ q y)) =
      spinSand T (M.ρ (q x * (q y)⁻¹)) ∘ dirL (M := M) (fun i => v i x) (fun i => v i y) := by
  funext θ a
  let e : LatticeSite → S := fun z => if z = (0, 0) then y else x
  have h1 := Extract.rel_move hT (T a) (1, 0) (fun i z => v i (e z)) (fun z => q (e z)) θ
  have he1 : e (1, 0) = x := ite_eq_right (by decide)
  have he0 : e (0, 0) = y := ite_eq_left rfl
  unfold Extract.rel moveCfg at h1
  rw [spin_inner_sub] at h1
  simp only [he1, he0] at h1
  have h2 := sub_left_injective h1
  exact h2

lemma spin_dirL_le {r : ℕ} (v w : Fin r → Fin M.dim → ℝ) {S : ℝ} (hS : 0 ≤ S) (hv : ∀ i a, |v i a| ≤ S)
    (hw : ∀ i a, |w i a| ≤ S) : ‖dirL v w‖ ≤ r * S := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun θ => ?_
  have key : ∀ u : Fin r → Fin M.dim → ℝ, (∀ i a, |u i a| ≤ S) →
      ‖(fun a => ∑ i, θ i * u i a : Fin M.dim → ℝ)‖ ≤ r * S * ‖θ‖ := by
    intro u hu
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
    rw [Real.norm_eq_abs]
    calc |∑ i, θ i * u i a| ≤ ∑ i, |θ i * u i a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin r, ‖θ‖ * S := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_mul (norm_le_pi_norm θ i) (hu i a) (abs_nonneg _) (norm_nonneg _)
      _ = r * S * ‖θ‖ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [Extract.dirL_apply]
  exact (Prod.norm_def _).trans_le (max_le (key v hv) (key w hw))

/-- Derivatives of the ratio of two moved spins, uniformly in the spins. -/
theorem exists_ratio_bound (hT : IsLieFrame M T) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {S : Type*} (r : ℕ) (v : Fin r → S → Fin M.dim → ℝ) (q : S → M.G) (x y : S) (s : ℝ), 0 ≤ s →
      (∀ i a, |v i x a| ≤ s) → (∀ i a, |v i y a| ≤ s) →
      ContDiff ℝ 8 (fun θ => ratioVec T (moveCfg M T v θ q x) (moveCfg M T v θ q y)) ∧ ∀ i : ℕ, 1 ≤ i → i ≤ 8 →
        ‖iteratedFDeriv ℝ i (fun θ => ratioVec T (moveCfg M T v θ q x) (moveCfg M T v θ q y)) 0‖ ≤
          (C * (r * s)) ^ i := by
  let D : ℕ → ℝ := fun i => ∑ k, ‖iteratedFDeriv ℝ i (spinSand (M := M) T (Extract.unitMat _ k)) 0‖
  have hD : ∀ i, 0 ≤ D i := fun i => Finset.sum_nonneg fun k _ => norm_nonneg _
  refine ⟨1 + ∑ i ∈ Finset.range 9, D i, le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hD i),
    fun r v q x y s hs hv hw => ?_⟩
  set C := 1 + ∑ i ∈ Finset.range 9, D i with hC
  have hC1 : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hD i)
  rw [ratioVec_move hT]
  set U := M.ρ (q x * (q y)⁻¹)
  set J := dirL (M := M) (fun i => v i x) (fun i => v i y)
  have hW := contDiff_spinSand (M := M) T U
  refine ⟨hW.comp J.contDiff, fun i hi1 hi => ?_⟩
  have hi' : ((i : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hi
  have hDi : ‖iteratedFDeriv ℝ i (spinSand (M := M) T U) 0‖ ≤ D i := by
    rw [spinSand_sum U, iteratedFDeriv_fun_sum_apply fun k _ =>
      (((contDiff_spinSand T (Extract.unitMat _ k)).const_smul (Extract.coordMat U k)).contDiffAt.of_le hi')]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have h3 := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := i) (a := Extract.coordMat U k)
      (x := (0 : Extract.Two M)) ((contDiff_spinSand T (Extract.unitMat _ k)).contDiffAt.of_le hi')
    change ‖iteratedFDeriv ℝ i (Extract.coordMat U k • spinSand (M := M) T (Extract.unitMat _ k)) 0‖ ≤ _
    rw [h3, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Extract.abs_coordMat_le _ k)
  have h4 := spin_comp_linear J (x := 0) (hW.contDiffAt) hi
  rw [map_zero] at h4
  have hJn : ‖J‖ ≤ r * s := spin_dirL_le _ _ hs hv hw
  have hDC : D i ≤ C := by
    have := Finset.single_le_sum (fun i _ => hD i) (Finset.mem_range.mpr (by omega : i < 9))
    linarith
  refine h4.trans ?_
  calc _ ≤ C * (r * s) ^ i := mul_le_mul (hDi.trans hDC) (pow_le_pow_left₀ (norm_nonneg _) hJn i)
        (by positivity) (by linarith)
    _ ≤ C ^ i * (r * s) ^ i := mul_le_mul_of_nonneg_right (le_self_pow₀ hC1 (by omega)) (by positivity)
    _ = _ := (mul_pow _ _ _).symm

/-- **A short range combination along moved spins.** -/
theorem ShortRow.exists_along (hT : IsLieFrame M T) : ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ {m : ℕ} [NeZero m]
    {w : TorusConfig M m → Fin M.dim → ℝ} {C ε : ℝ} {k₀ : ℕ} {Y₀ : TorusSite m}, ShortRow T m w C ε k₀ Y₀ →
    ∀ (t₁ s : ℝ), 0 ≤ t₁ → 0 ≤ s → ∀ (r : ℕ) (v : Fin r → TorusSite m → Fin M.dim → ℝ) (V : TorusConfig M m),
      (∀ (z : TorusSite m) (d : Bool), torusSiteDist m z Y₀ ≤ k₀ → torusBondChord M m V (z, d) ≤ t₁) →
      (∀ i Y a, torusSiteDist m Y Y₀ ≤ k₀ → |v i Y a| ≤ s) →
      ContDiff ℝ 8 (fun θ : Fin r → ℝ => w (moveCfg M T v θ V)) ∧
        ‖w V‖ ≤ C * (k₀ * t₁) + ε * Real.sqrt M.repDim ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ 8 →
          ‖iteratedFDeriv ℝ j (fun θ : Fin r → ℝ => w (moveCfg M T v θ V)) 0‖ ≤ C * (C₁ * (r * s)) ^ j := by
  obtain ⟨C₁, hC₁, hratio⟩ := exists_ratio_bound hT
  refine ⟨C₁, hC₁, ?_⟩
  rintro m _ w C ε k₀ Y₀ ⟨ι, _, c, site, hw, hC, hε, hsupp⟩ t₁ s ht₁ hs r v V hV hv
  have hY₀ : torusSiteDist m Y₀ Y₀ ≤ k₀ := by rw [torusSiteDist_self]; exact Nat.zero_le _
  have hform : (fun θ : Fin r → ℝ => w (moveCfg M T v θ V)) =
      fun θ => ∑ k, c k • ratioVec T (moveCfg M T v θ V (site k)) (moveCfg M T v θ V Y₀) := by
    funext θ a
    rw [hw, Finset.sum_apply]
    rfl
  have hsmooth : ∀ k, ContDiff ℝ 8 (fun θ => ratioVec T (moveCfg M T v θ V (site k)) (moveCfg M T v θ V Y₀)) :=
    fun k => by
      rw [ratioVec_move hT]
      exact (contDiff_spinSand T _).comp (ContinuousLinearMap.contDiff _)
  refine ⟨?_, ?_, fun j hj1 hj => ?_⟩
  · rw [hform]
    exact ContDiff.sum fun k _ => (hsmooth k).const_smul (c k)
  · refine (pi_norm_le_iff_of_nonneg ?_).mpr fun a => ?_
    · have h1 : 0 ≤ C := (Finset.sum_nonneg fun k _ => abs_nonneg _).trans hC
      have h2 : 0 ≤ ε := (abs_nonneg _).trans hε
      positivity
    have hone : |frobInner (T a) 1| ≤ Real.sqrt M.repDim := (abs_coord_le hT a 1).trans (fnorm_one M).le
    have hterm : ∀ k, |c k| * |frobInner (T a) (M.ρ (V (site k)) * (M.ρ (V Y₀))ᴴ) - frobInner (T a) 1| ≤
        |c k| * (k₀ * t₁) := fun k => by
      by_cases hk : c k = 0
      · rw [hk, abs_zero, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h1 := chord_path V ht₁ Y₀ k₀ hV k₀ le_rfl (site k) (hsupp k hk)
      exact (abs_ratio_sub_le hT a _ _).trans h1
    rw [Real.norm_eq_abs, hw]
    calc |∑ k, c k * frobInner (T a) (M.ρ (V (site k)) * (M.ρ (V Y₀))ᴴ)|
        = |∑ k, c k * (frobInner (T a) (M.ρ (V (site k)) * (M.ρ (V Y₀))ᴴ) - frobInner (T a) 1) +
            (∑ k, c k) * frobInner (T a) 1| := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
      _ ≤ ∑ k, |c k| * (k₀ * t₁) + ε * Real.sqrt M.repDim := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [abs_mul]; exact hterm k
          · rw [abs_mul]
            exact mul_le_mul hε hone (abs_nonneg _) ((abs_nonneg _).trans hε)
      _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact add_le_add (mul_le_mul_of_nonneg_right hC (by positivity)) le_rfl
  · have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hj
    rw [hform, iteratedFDeriv_fun_sum_apply fun k _ => ((hsmooth k).const_smul (c k)).contDiffAt.of_le hj']
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ k, |c k| * (C₁ * (r * s)) ^ j := Finset.sum_le_sum fun k _ => by
          have h3 := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := j) (a := c k) (x := (0 : Fin r → ℝ))
            ((hsmooth k).contDiffAt.of_le hj')
          change ‖iteratedFDeriv ℝ j (c k • fun θ => ratioVec T (moveCfg M T v θ V (site k))
            (moveCfg M T v θ V Y₀)) 0‖ ≤ _
          rw [h3, norm_smul, Real.norm_eq_abs]
          by_cases hk : c k = 0
          · rw [hk, abs_zero, zero_mul, zero_mul]
          exact mul_le_mul_of_nonneg_left ((hratio r v V (site k) Y₀ s hs
            (fun i a => hv i _ a (hsupp k hk)) (fun i a => hv i _ a hY₀)).2 j hj1 hj) (abs_nonneg _)
      _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right hC (by positivity)

end PCMMassGap
