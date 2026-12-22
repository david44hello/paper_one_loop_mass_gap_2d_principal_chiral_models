-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasOldCalc30B
import Mathlib

/-!
# Section 3, the gas of one step: first and second order of a ratio of output spins

For a fixed reference spin `V₀` let `u_s = V_s V₀* - 1`. Then
`⟨T, V_s V_r*⟩ = ⟨T, u_s⟩ - ⟨T, u_r⟩ + ⟨T, u_s u_r*⟩` for every element `T` of the Lie algebra.

* `stat_ratio_split`: this identity in real coordinates.
* `stat_rel_sm`: size and eight derivatives of the coordinates of `u_s` along moved spins.
* `stat_combine`: a sum over ratios with small linear part is of second order.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ContDiff Topology
open Classical
open Extract (coordMat unitMat sandwich dirL)

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-! ### 1. Coordinates -/

lemma stat_inner_unit {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (k : Fin N × Fin N × Bool) :
    frobInner (unitMat N k) X = coordMat X k := by
  obtain ⟨i, j, b⟩ := k
  unfold frobInner unitMat coordMat
  rw [Matrix.conjTranspose_single, Matrix.trace_single_mul]
  cases b <;> simp

lemma stat_inner_zero {N : ℕ} {B : Matrix (Fin N) (Fin N) ℂ} (hB : Bᴴ = -B) : frobInner B 1 = 0 := by
  have h1 : frobInner B 1 = (B.trace).re := by
    unfold frobInner
    rw [mul_one, Matrix.trace_conjTranspose]; simp
  have h2 : frobInner B 1 = -(B.trace).re := by
    unfold frobInner
    rw [mul_one, hB, Matrix.trace_neg]; simp
  linarith

lemma stat_inner_star {N : ℕ} {B : Matrix (Fin N) (Fin N) ℂ} (hB : Bᴴ = -B) (X : Matrix (Fin N) (Fin N) ℂ) :
    frobInner B Xᴴ = -frobInner B X := by
  have h1 : frobInner B Xᴴ = ((X * B).trace).re := by
    unfold frobInner
    rw [← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose]; simp
  rw [h1]
  unfold frobInner
  rw [hB, Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm X B]; simp

/-- The bilinear form `⟨T_a, X Y*⟩` in real coordinates. -/
noncomputable def statBil (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (a : Fin M.dim)
    (k l : Fin M.repDim × Fin M.repDim × Bool) : ℝ := frobInner (T a) (unitMat _ k * (unitMat _ l)ᴴ)

lemma stat_bil_sum (a : Fin M.dim) (X Y : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    frobInner (T a) (X * Yᴴ) = ∑ k, ∑ l, statBil T a k l * (coordMat X k * coordMat Y l) := by
  conv_lhs => rw [Extract.eq_sum_unitMat X, Extract.eq_sum_unitMat Y]
  rw [Finset.sum_mul]
  change Extract.pairL (T a) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.conjTranspose_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  change frobInner (T a) (coordMat X k • unitMat _ k * (coordMat Y l • unitMat _ l)ᴴ) = _
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Extract.frobInner_smul_right', star_trivial,
    Extract.frobInner_smul_right']
  unfold statBil; ring

/-- The coordinates of `V_s V₀* - 1`. -/
noncomputable def statRel (M : PCMGroupRep) (u v : M.G) (k : Fin M.repDim × Fin M.repDim × Bool) : ℝ :=
  coordMat (M.ρ u * (M.ρ v)ᴴ - 1) k

/-- **First and second order of a ratio.** -/
lemma stat_ratio_split (hT : IsLieFrame M T) (a : Fin M.dim) (u v w : M.G) :
    ratioVec T u v a = ratioVec T u w a - ratioVec T v w a +
      ∑ k, ∑ l, statBil T a k l * (statRel M u w k * statRel M v w l) := by
  have h0 := stat_inner_zero (hT.skew a)
  have h1 : M.ρ u * (M.ρ v)ᴴ = (M.ρ u * (M.ρ w)ᴴ) * (M.ρ v * (M.ρ w)ᴴ)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (M.ρ w)ᴴ,
      M.ρ_unitary, Matrix.one_mul]
  have h2 := (stat_bil_sum (T := T) a (M.ρ u * (M.ρ w)ᴴ - 1) (M.ρ v * (M.ρ w)ᴴ - 1)).symm
  unfold statRel ratioVec
  rw [h2, h1]
  set X := M.ρ u * (M.ρ w)ᴴ
  set Y := M.ρ v * (M.ρ w)ᴴ
  have h3 : (X - 1) * (Y - 1)ᴴ = X * Yᴴ - X - Yᴴ + 1 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.one_mul]
    abel
  rw [h3, Extract.frobInner_add_right', spin_inner_sub, spin_inner_sub, stat_inner_star (hT.skew a) Y, h0]
  ring

/-! ### 2. Derivatives along moved spins -/

lemma stat_sand_eq (hT : IsLieFrame M T) (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {S : Type*} {r : ℕ}
    (v : Fin r → S → Fin M.dim → ℝ) (q : S → M.G) (x y : S) :
    (fun θ => frobInner B (M.ρ (moveCfg M T v θ q x) * (M.ρ (moveCfg M T v θ q y))ᴴ)) =
      sandwich T B (M.ρ (q x * (q y)⁻¹)) ∘ dirL (M := M) (fun i => v i x) (fun i => v i y) := by
  funext θ
  let e : LatticeSite → S := fun z => if z = (0, 0) then y else x
  have h1 := Extract.rel_move hT B (1, 0) (fun i z => v i (e z)) (fun z => q (e z)) θ
  have he1 : e (1, 0) = x := ite_eq_right (by decide)
  have he0 : e (0, 0) = y := ite_eq_left rfl
  unfold Extract.rel moveCfg at h1
  rw [spin_inner_sub] at h1
  simp only [he1, he0] at h1
  exact sub_left_injective h1

/-- Derivatives of `⟨B, V_x V_y*⟩` along moved spins, uniformly in the spins. -/
lemma stat_sand_bound (hT : IsLieFrame M T) (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {S : Type*} (r : ℕ) (v : Fin r → S → Fin M.dim → ℝ) (q : S → M.G) (x y : S) (s : ℝ), 0 ≤ s →
      (∀ i a, |v i x a| ≤ s) → (∀ i a, |v i y a| ≤ s) →
      ContDiff ℝ 8 (fun θ => frobInner B (M.ρ (moveCfg M T v θ q x) * (M.ρ (moveCfg M T v θ q y))ᴴ)) ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ 8 → ‖iteratedFDeriv ℝ i
        (fun θ => frobInner B (M.ρ (moveCfg M T v θ q x) * (M.ρ (moveCfg M T v θ q y))ᴴ)) 0‖ ≤ (C * (r * s)) ^ i := by
  let D : ℕ → ℝ := fun i => ∑ k, ‖iteratedFDeriv ℝ i (sandwich T B (unitMat _ k)) 0‖
  have hD : ∀ i, 0 ≤ D i := fun i => Finset.sum_nonneg fun k _ => norm_nonneg _
  refine ⟨1 + ∑ i ∈ Finset.range 9, D i, le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hD i),
    fun r v q x y s hs hv hw => ?_⟩
  set C := 1 + ∑ i ∈ Finset.range 9, D i with hC
  have hC1 : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hD i)
  rw [stat_sand_eq hT]
  set U := M.ρ (q x * (q y)⁻¹)
  set J := dirL (M := M) (fun i => v i x) (fun i => v i y)
  have hW : ∀ U, ContDiff ℝ 8 (sandwich T B U) := fun U => (Extract.contDiff_sandwich T B U).of_le le_top
  refine ⟨(hW U).comp J.contDiff, fun i hi1 hi => ?_⟩
  have hi' : ((i : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hi
  have hDi : ‖iteratedFDeriv ℝ i (sandwich T B U) 0‖ ≤ D i := by
    have e1 : sandwich T B U = fun p => ∑ k, coordMat U k • sandwich T B (unitMat _ k) p :=
      funext fun p => Extract.sandwich_sum B U p
    rw [e1, iteratedFDeriv_fun_sum_apply fun k _ =>
      (((hW (unitMat _ k)).const_smul (coordMat U k)).contDiffAt.of_le hi')]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have h3 := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := i) (a := coordMat U k)
      (x := (0 : Extract.Two M)) ((hW (unitMat _ k)).contDiffAt.of_le hi')
    change ‖iteratedFDeriv ℝ i (coordMat U k • sandwich T B (unitMat _ k)) 0‖ ≤ _
    rw [h3, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Extract.abs_coordMat_le _ k)
  have h4 := spin_comp_linear J (x := 0) ((hW U).contDiffAt) hi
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

/-- Subtracting a constant does not change the derivatives. -/
lemma stat_sm_sub_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E} {c e : ℝ}
    (hf : ContDiffAt ℝ 8 f x) (h0 : |f x - e| ≤ c) (h : ∀ i : ℕ, 1 ≤ i → i ≤ 8 → ‖iteratedFDeriv ℝ i f x‖ ≤ c) :
    OldSm (fun y => f y - e) x c := by
  refine ⟨hf.sub contDiffAt_const, fun i hi => ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [norm_iteratedFDeriv_zero]; exact h0
  · have h1 := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := i) (x := x) (f := f) (g := fun _ => -e)
      (hf.of_le (old_cast hi)) contDiffAt_const
    rw [iteratedFDeriv_const_of_ne hi0.ne', Pi.zero_apply, add_zero] at h1
    have h2 : (fun y => f y - e) = f + fun _ => -e := by funext y; simp [sub_eq_add_neg]
    rw [h2, h1]
    exact h i hi0 hi

/-- A coordinate of a ratio is at most the chord. -/
lemma stat_inner_chord {B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hB : frobNormSq B = 1) (u v : M.G) :
    |frobInner B (M.ρ u * (M.ρ v)ᴴ) - frobInner B 1| ≤ M.chordDist u v := by
  have h1 := Extract.abs_rel_le_chord (M := M) B (1, 0) (fun z => if z = (0, 0) then v else u)
  unfold Extract.rel at h1
  rw [hB, Real.sqrt_one, one_mul, spin_inner_sub] at h1
  simpa using h1

lemma stat_unit_norm {N : ℕ} (k : Fin N × Fin N × Bool) : frobNormSq (unitMat N k) = 1 := by
  unfold frobNormSq
  rw [stat_inner_unit]
  obtain ⟨i, j, b⟩ := k
  cases b <;> simp [coordMat, unitMat]

/-- Size and derivatives of the coordinates of a ratio, uniformly in the spins. -/
theorem stat_rel_sm (hT : IsLieFrame M T) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {S : Type*} {r : ℕ}, r ≤ 8 → ∀ (v : Fin r → S → Fin M.dim → ℝ) (q : S → M.G) (x y : S) (s c : ℝ), 0 ≤ s →
      C * s ≤ 1 → (∀ i a, |v i x a| ≤ s) → (∀ i a, |v i y a| ≤ s) → M.chordDist (q x) (q y) ≤ c → C * s ≤ c →
      (∀ a, OldSm (fun θ => ratioVec T (moveCfg M T v θ q x) (moveCfg M T v θ q y) a) 0 c) ∧
      ∀ k, OldSm (fun θ => statRel M (moveCfg M T v θ q x) (moveCfg M T v θ q y) k) 0 c := by
  choose C₁ h₁1 h₁ using fun a : Fin M.dim => stat_sand_bound hT (T a)
  choose C₂ h₂1 h₂ using fun k : Fin M.repDim × Fin M.repDim × Bool => stat_sand_bound hT (unitMat M.repDim k)
  have hs₁ : 0 ≤ ∑ a, C₁ a := Finset.sum_nonneg fun a _ => zero_le_one.trans (h₁1 a)
  have hs₂ : 0 ≤ ∑ k, C₂ k := Finset.sum_nonneg fun k _ => zero_le_one.trans (h₂1 k)
  refine ⟨8 * (1 + ∑ a, C₁ a + ∑ k, C₂ k), by linarith, ?_⟩
  intro S r hr v q x y s c hs hCs hv hw hchord hCc
  have hr' : (r : ℝ) ≤ 8 := by exact_mod_cast hr
  have hc0 : 0 ≤ c := (by positivity : 0 ≤ 8 * (1 + ∑ a, C₁ a + ∑ k, C₂ k) * s).trans hCc
  have key : ∀ (C : ℝ), 1 ≤ C → C ≤ 1 + ∑ a, C₁ a + ∑ k, C₂ k → ∀ i : ℕ, 1 ≤ i → (C * (r * s)) ^ i ≤ c := by
    intro C hC1 hC i hi
    have h1 : C * (r * s) ≤ 8 * (1 + ∑ a, C₁ a + ∑ k, C₂ k) * s := by
      calc C * (r * s) ≤ (1 + ∑ a, C₁ a + ∑ k, C₂ k) * (8 * s) := by gcongr
        _ = _ := by ring
    exact (pow_le_of_le_one (by positivity) (h1.trans hCs) (by omega)).trans (h1.trans hCc)
  have hq : moveCfg M T v 0 q = q := moveCfg_zero v q
  constructor
  · intro a
    obtain ⟨e1, e2⟩ := h₁ a r v q x y s hs hv hw
    have hCa : C₁ a ≤ 1 + ∑ a, C₁ a + ∑ k, C₂ k := by
      have := Finset.single_le_sum (fun a _ => zero_le_one.trans (h₁1 a)) (Finset.mem_univ a)
      linarith
    have h3 := stat_sm_sub_const (c := c) (e := frobInner (T a) 1) e1.contDiffAt (by
        rw [hq]; exact (abs_ratio_sub_le hT a _ _).trans hchord)
      fun i hi1 hi => (e2 i hi1 hi).trans (key _ (h₁1 a) hCa i hi1)
    simp only [stat_inner_zero (hT.skew a), sub_zero] at h3
    exact h3
  · intro k
    obtain ⟨e1, e2⟩ := h₂ k r v q x y s hs hv hw
    have hCk : C₂ k ≤ 1 + ∑ a, C₁ a + ∑ k, C₂ k := by
      have := Finset.single_le_sum (fun k _ => zero_le_one.trans (h₂1 k)) (Finset.mem_univ k)
      linarith
    have h3 := stat_sm_sub_const (c := c) (e := frobInner (unitMat M.repDim k) 1) e1.contDiffAt (by
        rw [hq]; exact (stat_inner_chord (stat_unit_norm k) _ _).trans hchord)
      fun i hi1 hi => (e2 i hi1 hi).trans (key _ (h₂1 k) hCk i hi1)
    have h4 : (fun θ => statRel M (moveCfg M T v θ q x) (moveCfg M T v θ q y) k) = fun θ =>
        frobInner (unitMat M.repDim k) (M.ρ (moveCfg M T v θ q x) * (M.ρ (moveCfg M T v θ q y))ᴴ) -
          frobInner (unitMat M.repDim k) 1 := by
      funext θ
      rw [← spin_inner_sub, stat_inner_unit]; rfl
    rw [h4]; exact h3

/-! ### 3. Sums over ratios -/

/-- A linear form that is small on scalar fields is small on families of smooth functions. -/
lemma stat_lin_sm {E ι S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] (x₀ : E) (N : S → Prop)
    (coef : ι → ℝ) (src ref : ι → S) {ε c : ℝ} (hε : 0 ≤ ε) (hc : 0 ≤ c)
    (hN : ∀ κ, coef κ ≠ 0 → N (src κ) ∧ N (ref κ))
    (hlin : ∀ (w : S → ℝ) (B : ℝ), (∀ Y, |w Y| ≤ B) → |∑ κ, coef κ * (w (src κ) - w (ref κ))| ≤ ε * B)
    (f : S → E → ℝ) (hf : ∀ Y, N Y → OldSm (f Y) x₀ c) :
    OldSm (fun θ => ∑ κ, coef κ * (f (src κ) θ - f (ref κ) θ)) x₀ (ε * c) := by
  let g : S → E → ℝ := fun Y => if N Y then f Y else fun _ => 0
  have hg : ∀ Y, OldSm (g Y) x₀ c := fun Y => by
    by_cases h : N Y
    · simp only [g, h, ite_true]; exact hf Y h
    · simp only [g, h, ite_false]
      exact (old_sm_const (E := E) (x := x₀) (0 : ℝ)).mono (by simpa using hc)
  have hfg : (fun θ => ∑ κ, coef κ * (f (src κ) θ - f (ref κ) θ)) =
      fun θ => ∑ κ, coef κ • (g (src κ) θ + (-1 : ℝ) • g (ref κ) θ) := by
    funext θ
    refine Finset.sum_congr rfl fun κ _ => ?_
    by_cases h : coef κ = 0
    · simp [h]
    · simp only [g, (hN κ h).1, (hN κ h).2, ite_true, smul_eq_mul]; ring
  have hsm : ∀ κ, ContDiffAt ℝ 8 (fun θ => coef κ • (g (src κ) θ + (-1 : ℝ) • g (ref κ) θ)) x₀ := fun κ =>
    ((hg _).1.add ((hg _).1.const_smul (-1 : ℝ))).const_smul (coef κ)
  rw [hfg]
  refine ⟨ContDiffAt.sum fun κ _ => hsm κ, fun i hi => ?_⟩
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun μ => ?_
  have hi' := old_cast hi
  rw [iteratedFDeriv_fun_sum_apply fun κ _ => (hsm κ).of_le hi', ContinuousMultilinearMap.sum_apply]
  have h1 : ∀ κ, iteratedFDeriv ℝ i (fun θ => coef κ • (g (src κ) θ + (-1 : ℝ) • g (ref κ) θ)) x₀ μ =
      coef κ * (iteratedFDeriv ℝ i (g (src κ)) x₀ μ - iteratedFDeriv ℝ i (g (ref κ)) x₀ μ) := fun κ => by
    have e1 := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := i) (a := (-1 : ℝ)) (x := x₀)
      ((hg (ref κ)).1.of_le hi')
    have e2 := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := i) (x := x₀) (f := g (src κ)) (g := (-1 : ℝ) • g (ref κ))
      ((hg (src κ)).1.of_le hi') (((hg (ref κ)).1.const_smul (-1 : ℝ)).of_le hi')
    have e3 := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := i) (a := coef κ) (x := x₀)
      (f := g (src κ) + (-1 : ℝ) • g (ref κ))
      (((hg (src κ)).1.add ((hg (ref κ)).1.const_smul (-1 : ℝ))).of_le hi')
    change iteratedFDeriv ℝ i (coef κ • (g (src κ) + (-1 : ℝ) • g (ref κ))) x₀ μ = _
    rw [e3, e2, e1]
    simp only [ContinuousMultilinearMap.smul_apply, ContinuousMultilinearMap.add_apply, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun κ _ => h1 κ, Real.norm_eq_abs, mul_assoc]
  exact hlin (fun Y => iteratedFDeriv ℝ i (g Y) x₀ μ) _ fun Y => (ContinuousMultilinearMap.le_opNorm _ μ).trans
    (mul_le_mul_of_nonneg_right ((hg Y).2 i hi) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

/-- **Sums over ratios with a small linear part are of second order.** -/
theorem stat_combine (hT : IsLieFrame M T) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {E ι S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] (V : E → S → M.G) (x₀ : E) (o : S)
      (N : S → Prop) (coef : ι → ℝ) (src ref : ι → S) (Q ε c : ℝ), 0 ≤ ε → 0 ≤ c → ∑ κ, |coef κ| ≤ Q →
      (∀ κ, coef κ ≠ 0 → N (src κ) ∧ N (ref κ)) →
      (∀ (w : S → ℝ) (B : ℝ), (∀ Y, |w Y| ≤ B) → |∑ κ, coef κ * (w (src κ) - w (ref κ))| ≤ ε * B) →
      (∀ Y, N Y → (∀ a, OldSm (fun θ => ratioVec T (V θ Y) (V θ o) a) x₀ c) ∧
        ∀ k, OldSm (fun θ => statRel M (V θ Y) (V θ o) k) x₀ c) →
      ∀ a, OldSm (fun θ => ∑ κ, coef κ * ratioVec T (V θ (src κ)) (V θ (ref κ)) a) x₀ (ε * c + Q * (C * c ^ 2)) := by
  have hnn : 0 ≤ ∑ a : Fin M.dim, ∑ k, ∑ l, |statBil T a k l| :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  refine ⟨1 + 2 ^ 8 * ∑ a : Fin M.dim, ∑ k, ∑ l, |statBil T a k l|, by linarith, ?_⟩
  intro E ι S _ _ _ V x₀ o N coef src ref Q ε c hε hc hQ hN hlin hV a
  set C := 1 + 2 ^ 8 * ∑ a : Fin M.dim, ∑ k, ∑ l, |statBil T a k l| with hC
  have hform : (fun θ => ∑ κ, coef κ * ratioVec T (V θ (src κ)) (V θ (ref κ)) a) = fun θ =>
      (∑ κ, coef κ * (ratioVec T (V θ (src κ)) (V θ o) a - ratioVec T (V θ (ref κ)) (V θ o) a)) +
        ∑ κ, coef κ • ∑ k, ∑ l, statBil T a k l •
          (statRel M (V θ (src κ)) (V θ o) k * statRel M (V θ (ref κ)) (V θ o) l) := by
    funext θ
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [stat_ratio_split hT a _ _ (V θ o)]
    simp only [smul_eq_mul]; ring
  rw [hform]
  refine (stat_lin_sm x₀ N coef src ref hε hc hN hlin (fun Y θ => ratioVec T (V θ Y) (V θ o) a)
    fun Y hY => (hV Y hY).1 a).add ?_
  have hq : ∀ κ, coef κ ≠ 0 → OldSm (fun θ => ∑ k, ∑ l, statBil T a k l •
      (statRel M (V θ (src κ)) (V θ o) k * statRel M (V θ (ref κ)) (V θ o) l)) x₀ (C * c ^ 2) := fun κ hκ => by
    have h1 : ∀ k l, OldSm (fun θ => statRel M (V θ (src κ)) (V θ o) k * statRel M (V θ (ref κ)) (V θ o) l) x₀
        (2 ^ 8 * c ^ 2) := fun k l => by
      have h2 := OldSm.bilin (ContinuousLinearMap.mul ℝ ℝ) ((hV _ (hN κ hκ).1).2 k) ((hV _ (hN κ hκ).2).2 l)
      refine OldSm.mono h2 ?_
      have h3 : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
      calc _ ≤ 1 * (2 ^ 8 * (c * c)) := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = _ := by ring
    refine (old_sm_sum Finset.univ fun k _ => old_sm_sum Finset.univ fun l _ => (h1 k l).smul (statBil T a k l)).mono ?_
    have h4 : ∑ k, ∑ l, |statBil T a k l| ≤ ∑ a : Fin M.dim, ∑ k, ∑ l, |statBil T a k l| :=
      Finset.single_le_sum (f := fun a : Fin M.dim => ∑ k, ∑ l, |statBil T a k l|)
        (fun a _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => abs_nonneg _) (Finset.mem_univ a)
    calc ∑ k, ∑ l, |statBil T a k l| * (2 ^ 8 * c ^ 2) = 2 ^ 8 * (∑ k, ∑ l, |statBil T a k l|) * c ^ 2 := by
          simp only [← Finset.sum_mul]; ring
      _ ≤ C * c ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg c)
          rw [hC]; linarith
  refine (old_sm_sum (k := fun κ => |coef κ| * (C * c ^ 2)) Finset.univ fun κ _ => ?_).mono ?_
  · by_cases h : coef κ = 0
    · simp only [h, zero_smul, abs_zero, zero_mul]
      exact (old_sm_const (E := E) (x := x₀) (0 : ℝ)).mono (by simp)
    · exact (hq κ h).smul (coef κ)
  · rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hQ (by positivity)

end PCMMassGap
