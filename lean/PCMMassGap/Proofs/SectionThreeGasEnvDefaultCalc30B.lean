-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeLogCurve30B
public import PCMMassGap.Proofs.SectionThreeGasDefs30B
import Mathlib

/-!
# Section 3, the gas of one step: eight derivatives of the opened defaults, calculus

`v1.tex` lines 1041-1066, `[SharpO4, Appendix D.1]`. A default is a smooth step function of the square of the distance of
two matrices. The matrices move by exponentials of the coordinates.

* `EnvdJet`: the derivatives of order `j ≤ 8` at a point are at most `K D ^ j`.
* `envd_comp`: composition with a fixed smooth function, with one constant on a compact set.
* `envd_exp`: a spin that moves on the left by an exponential.
* `envd_step`: a smooth step function of `c₁ |A - B|²`. Each derivative costs a factor `s ≥ |c₁|`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ContDiff Topology
open Classical Filter
open LogCurve (Mat lieL)

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

section Jet

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Eight times differentiable at `x`, with derivatives of order `j ≤ 8` at most `K D ^ j`. -/
def EnvdJet (f : E → F) (x : E) (K D : ℝ) : Prop :=
  ContDiffAt ℝ 8 f x ∧ ∀ j : ℕ, j ≤ 8 → ‖iteratedFDeriv ℝ j f x‖ ≤ K * D ^ j

lemma envd_order {j : ℕ} (hj : j ≤ 8) : ((j : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hj

lemma EnvdJet.norm_le {f : E → F} {x : E} {K D : ℝ} (h : EnvdJet f x K D) : ‖f x‖ ≤ K := by
  have := h.2 0 (by norm_num)
  rwa [norm_iteratedFDeriv_zero, pow_zero, mul_one] at this

lemma EnvdJet.nonneg {f : E → F} {x : E} {K D : ℝ} (h : EnvdJet f x K D) : 0 ≤ K :=
  (norm_nonneg _).trans h.norm_le

lemma EnvdJet.mono {f : E → F} {x : E} {K K' D D' : ℝ} (h : EnvdJet f x K D) (hD : 0 ≤ D) (hK : K ≤ K')
    (hDD : D ≤ D') : EnvdJet f x K' D' :=
  ⟨h.1, fun j hj => (h.2 j hj).trans (mul_le_mul hK (pow_le_pow_left₀ hD hDD j) (pow_nonneg hD j)
    (h.nonneg.trans hK))⟩

lemma EnvdJet.congr {f g : E → F} {x : E} {K D : ℝ} (h : EnvdJet f x K D) (hg : g =ᶠ[𝓝 x] f) :
    EnvdJet g x K D :=
  ⟨h.1.congr_of_eventuallyEq hg, fun j hj => by
    rw [(hg.iteratedFDeriv ℝ j).eq_of_nhds]; exact h.2 j hj⟩

lemma envd_jet_const (c : F) {x : E} {K D : ℝ} (hc : ‖c‖ ≤ K) (hD : 0 ≤ D) : EnvdJet (fun _ : E => c) x K D := by
  refine ⟨contDiffAt_const, fun j _ => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [norm_iteratedFDeriv_zero, pow_zero, mul_one]; exact hc
  · rw [iteratedFDeriv_const_of_ne hj.ne']
    simp only [Pi.zero_apply, norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans hc) (pow_nonneg hD j)

lemma EnvdJet.add {f g : E → F} {x : E} {K K' D : ℝ} (hf : EnvdJet f x K D) (hg : EnvdJet g x K' D) :
    EnvdJet (fun y => f y + g y) x (K + K') D := by
  refine ⟨hf.1.add hg.1, fun j hj => ?_⟩
  change ‖iteratedFDeriv ℝ j (f + g) x‖ ≤ _
  rw [iteratedFDeriv_add_apply (hf.1.of_le (envd_order hj)) (hg.1.of_le (envd_order hj)), add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 j hj) (hg.2 j hj))

lemma EnvdJet.const_smul {f : E → F} {x : E} {K D : ℝ} (hf : EnvdJet f x K D) (c : ℝ) :
    EnvdJet (fun y => c • f y) x (|c| * K) D := by
  refine ⟨hf.1.const_smul c, fun j hj => ?_⟩
  change ‖iteratedFDeriv ℝ j (c • f) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (hf.1.of_le (envd_order hj)), norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.2 j hj) (abs_nonneg c)

/-- A convex combination of families with the same bounds. -/
lemma envd_jet_mean {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {f : ι → E → F}
    {x : E} {K D : ℝ} (h : ∀ i, EnvdJet (f i) x K D) : EnvdJet (fun y => ∑ i, w i • f i y) x K D := by
  have key : ∀ s : Finset ι, EnvdJet (fun y => ∑ i ∈ s, w i • f i y) x (∑ i ∈ s, w i * K) D := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      refine ⟨contDiffAt_const, fun j _ => ?_⟩
      rw [zero_mul]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [norm_iteratedFDeriv_zero, norm_zero]
      · rw [iteratedFDeriv_const_of_ne hj.ne']; simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have h1 := (h a).const_smul (w a)
      rw [abs_of_nonneg (hw a)] at h1
      exact h1.add ih
  have h2 := key Finset.univ
  rwa [← Finset.sum_mul, hw1, one_mul] at h2

/-- **Composition with a fixed smooth function**, with one constant for all points of a compact set. -/
theorem envd_comp {g : F → G} (hg : ContDiff ℝ 8 g) {S : Set F} (hS : IsCompact S) (K : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → F} {x : E} {D : ℝ}, 0 ≤ D →
      ContDiffAt ℝ 8 u x → u x ∈ S → (∀ j : ℕ, 1 ≤ j → j ≤ 8 → ‖iteratedFDeriv ℝ j u x‖ ≤ K * D ^ j) →
      EnvdJet (fun y => g (u y)) x C D := by
  have h1 : ∀ j : ℕ, j ≤ 8 → ∃ B : ℝ, ∀ y ∈ S, ‖iteratedFDeriv ℝ j g y‖ ≤ B := fun j hj =>
    hS.exists_bound_of_continuousOn (hg.continuous_iteratedFDeriv (envd_order hj)).continuousOn
  choose! B hB using h1
  let C₀ : ℝ := 1 + ∑ k ∈ Finset.range 9, |B k|
  have hC₀ : 1 ≤ C₀ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hBC : ∀ k ≤ 8, B k ≤ C₀ := fun k hk => by
    have h1 := Finset.single_le_sum (f := fun k => |B k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega : k < 9))
    have h2 := le_abs_self (B k)
    linarith
  set K' := max 1 K with hK'
  have hK1 : 1 ≤ K' := le_max_left _ _
  have h81 : (1 : ℝ) ≤ (8 : ℕ).factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero 8)
  refine ⟨(8 : ℕ).factorial * C₀ * K' ^ 8, ?_, fun {E} _ _ {u x D} hD hu hx hb => ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h81 hC₀) (one_le_pow₀ hK1)
  refine ⟨hg.contDiffAt.comp x hu, fun i hi => ?_⟩
  have h2 := norm_iteratedFDeriv_comp_le_at (g := g) (u := u) hg.contDiffAt hu hi (C := C₀) (D := K' * D)
    (fun j hj => (hB j (hj.trans hi) _ hx).trans (hBC j (hj.trans hi))) fun j hj1 hj => by
      refine (hb j hj1 (hj.trans hi)).trans ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hD j)
      exact (le_max_right 1 K).trans (le_self_pow₀ hK1 (by omega))
  refine h2.trans ?_
  have h3 : (i.factorial : ℝ) ≤ (8 : ℕ).factorial := by exact_mod_cast Nat.factorial_le hi
  rw [mul_pow, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hD i)
  exact mul_le_mul (mul_le_mul_of_nonneg_right h3 (by linarith)) (pow_le_pow_right₀ hK1 hi) (by positivity)
    (by positivity)

/-- The mixed derivative along the coordinates. -/
lemma EnvdJet.mixed {r : ℕ} (hr : r ≤ 8) {f : (Fin r → ℝ) → ℝ} {K D : ℝ} (h : EnvdJet f 0 K D) :
    |iteratedFDeriv ℝ r f 0 (fun i => Pi.single i 1)| ≤ K * D ^ r := by
  rw [← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ r f 0).le_opNorm _).trans ?_
  have h1 : ∏ i : Fin r, ‖(Pi.single i 1 : Fin r → ℝ)‖ = 1 :=
    Finset.prod_eq_one fun i _ => by rw [Pi.norm_single, norm_one]
  rw [h1, mul_one]
  exact h.2 r hr

/-- Pairs of families. -/
lemma envd_jet_prod {f : E → F} {g : E → G} {x : E} {K D : ℝ} (hf : EnvdJet f x K D) (hg : EnvdJet g x K D) :
    EnvdJet (fun y => (f y, g y)) x K D := by
  have hc : ContDiffAt ℝ 8 (fun y => (f y, g y)) x := hf.1.prodMk hg.1
  refine ⟨hc, fun j hj => ?_⟩
  have h1 := (ContinuousLinearMap.fst ℝ F G).iteratedFDeriv_comp_left hc (envd_order hj)
  have h2 := (ContinuousLinearMap.snd ℝ F G).iteratedFDeriv_comp_left hc (envd_order hj)
  refine ContinuousMultilinearMap.opNorm_le_bound ((norm_nonneg _).trans (hf.2 j hj)) fun v => ?_
  have h3 : (iteratedFDeriv ℝ j (fun y => (f y, g y)) x v).1 = iteratedFDeriv ℝ j f x v :=
    (congrFun (congrArg DFunLike.coe h1) v).symm
  have h4 : (iteratedFDeriv ℝ j (fun y => (f y, g y)) x v).2 = iteratedFDeriv ℝ j g x v :=
    (congrFun (congrArg DFunLike.coe h2) v).symm
  have hP : 0 ≤ ∏ i : Fin j, ‖v i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  rw [Prod.norm_def, h3, h4]
  exact max_le ((ContinuousMultilinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right (hf.2 j hj) hP))
    ((ContinuousMultilinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right (hg.2 j hj) hP))

/-- A product of two real families. -/
theorem envd_jet_mul (K : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
    {x : E} {D : ℝ}, 0 ≤ D → EnvdJet f x K D → EnvdJet g x K D → EnvdJet (fun y => f y * g y) x C D := by
  obtain ⟨C, hC, h⟩ := envd_comp (g := fun p : ℝ × ℝ => p.1 * p.2) (contDiff_fst.mul contDiff_snd)
    (isCompact_closedBall (0 : ℝ × ℝ) K) K
  refine ⟨C, hC, fun {E} _ _ {f g x D} hD hf hg => ?_⟩
  have h1 := envd_jet_prod hf hg
  exact h hD h1.1 (mem_closedBall_zero_iff.mpr h1.norm_le) fun j _ hj => h1.2 j hj

end Jet

/-! ### Exponentials -/

section Exp

variable {M : PCMGroupRep} {T : Fin M.dim → Mat M}

/-- The matrices of the group are bounded. -/
lemma envd_rho_bound (M : PCMGroupRep) : ∃ K : ℝ, 1 ≤ K ∧ ∀ g : M.G, ‖M.ρ g‖ ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_range M.ρ_continuous).isBounded.exists_norm_le
  exact ⟨max 1 K, le_max_left _ _, fun g => (hK _ ⟨g, rfl⟩).trans (le_max_right _ _)⟩

/-- **A spin that moves on the left by an exponential.** -/
theorem envd_exp (hT : IsLieFrame M T) (K : ℝ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {y : E → Fin M.dim → ℝ} {x : E} {D : ℝ}, 0 ≤ D →
      ContDiffAt ℝ 8 y x → ‖y x‖ ≤ K → (∀ j : ℕ, 1 ≤ j → j ≤ 8 → ‖iteratedFDeriv ℝ j y x‖ ≤ K * D ^ j) →
      ∀ v : M.G, EnvdJet (fun θ => M.ρ (expG M T (y θ) * v)) x C D := by
  obtain ⟨K₁, hK₁, hρ⟩ := envd_rho_bound M
  set K₂ := max K K₁
  have hg : ContDiff ℝ 8 fun p : (Fin M.dim → ℝ) × Mat M => NormedSpace.exp (lieL T p.1) * p.2 :=
    ((LogCurve.contDiff_expMat.of_le le_top).comp ((lieL T).contDiff.comp contDiff_fst)).mul contDiff_snd
  obtain ⟨C, hC, h⟩ := envd_comp hg (isCompact_closedBall (0 : (Fin M.dim → ℝ) × Mat M) K₂) K₂
  refine ⟨C, hC, fun {E} _ _ {y x D} hD hy hyK hyD v => ?_⟩
  have hyj : EnvdJet y x K₂ D := ⟨hy, fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [norm_iteratedFDeriv_zero, pow_zero, mul_one]; exact hyK.trans (le_max_left _ _)
    · exact (hyD j hj0 hj).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hD j))⟩
  have h1 := envd_jet_prod hyj (envd_jet_const (E := E) (x := x) (M.ρ v) ((hρ v).trans (le_max_right K K₁)) hD)
  have h2 := h hD h1.1 (mem_closedBall_zero_iff.mpr h1.norm_le) fun j _ hj => h1.2 j hj
  refine h2.congr (Eventually.of_forall fun θ => ?_)
  simp only [map_mul, LogCurve.rho_expG hT]

/-- Coordinates in the Euclidean norm and in the maximum norm. -/
lemma envd_ofLp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ} {y : E → EuclideanSpace ℝ (Fin d)} {x : E}
    (hy : ContDiffAt ℝ 8 y x) : ContDiffAt ℝ 8 (fun θ => (WithLp.ofLp (y θ) : Fin d → ℝ)) x ∧
      ∀ j : ℕ, j ≤ 8 → ‖iteratedFDeriv ℝ j (fun θ => (WithLp.ofLp (y θ) : Fin d → ℝ)) x‖ ≤ ‖iteratedFDeriv ℝ j y x‖ := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ) :=
    (EuclideanSpace.equiv (Fin d) ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ))
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a => ?_
    exact PiLp.norm_apply_le v a
  refine ⟨L.contDiff.contDiffAt.comp x hy, fun j hj => ?_⟩
  change ‖iteratedFDeriv ℝ j (L ∘ y) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_left hy (envd_order hj)]
  exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hL)

end Exp

/-! ### The step functions -/

section Step

/-- All derivatives of the smooth step function through order eight are bounded. -/
lemma envd_transition_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ (w : ℝ), ∀ j ≤ 8, ‖iteratedFDeriv ℝ j Real.smoothTransition w‖ ≤ C := by
  have hsm : ContDiff ℝ 8 Real.smoothTransition := Real.smoothTransition.contDiff
  have h1 : ∀ j : ℕ, j ≤ 8 → ∃ B : ℝ, ∀ y ∈ Set.Icc (-1 : ℝ) 2, ‖iteratedFDeriv ℝ j Real.smoothTransition y‖ ≤ B :=
    fun j hj => isCompact_Icc.exists_bound_of_continuousOn
      (hsm.continuous_iteratedFDeriv (envd_order hj)).continuousOn
  choose! B hB using h1
  refine ⟨1 + ∑ k ∈ Finset.range 9, |B k|, le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _),
    fun w j hj => ?_⟩
  set C := 1 + ∑ k ∈ Finset.range 9, |B k|
  have hC1 : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  by_cases hw : w ∈ Set.Icc (-1 : ℝ) 2
  · have h2 := Finset.single_le_sum (f := fun k => |B k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega : j < 9))
    have h3 := le_abs_self (B j)
    have h4 := hB j hj w hw
    linarith
  · have hc : ∃ c : ℝ, |c| ≤ 1 ∧ Real.smoothTransition =ᶠ[𝓝 w] fun _ => c := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
      rcases hw with hw | hw
      · refine ⟨0, by simp, ?_⟩
        filter_upwards [Iio_mem_nhds hw] with y hy
        exact Real.smoothTransition.zero_of_nonpos (by have := Set.mem_Iio.mp hy; linarith)
      · refine ⟨1, by simp, ?_⟩
        filter_upwards [Ioi_mem_nhds hw] with y hy
        exact Real.smoothTransition.one_of_one_le (by have := Set.mem_Ioi.mp hy; linarith)
    obtain ⟨c, hc1, hc⟩ := hc
    have h2 := ((envd_jet_const (E := ℝ) (x := w) (K := 1) (D := 1) c (by rwa [Real.norm_eq_abs]) zero_le_one).congr
      hc).2 j hj
    rw [one_pow, mul_one] at h2
    exact h2.trans hC1

/-- The square of the Hilbert-Schmidt norm is smooth. -/
lemma envd_contDiff_normSq (N : ℕ) :
    ContDiff ℝ 8 fun p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ => frobNormSq (p.1 - p.2) := by
  let Lf : ∀ i j, Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ := fun i j => LinearMap.toContinuousLinearMap
    { toFun := fun X => X i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h : (fun p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ => frobNormSq (p.1 - p.2)) =
      fun p => ∑ j, ∑ i, ((Lf i j (p.1 - p.2)).re ^ 2 + (Lf i j (p.1 - p.2)).im ^ 2) := by
    funext p
    rw [frobNormSq_eq_sum_normSq]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.normSq_apply]
    change _ = ((p.1 - p.2) i j).re ^ 2 + ((p.1 - p.2) i j).im ^ 2
    ring
  rw [h]
  refine ContDiff.sum fun j _ => ContDiff.sum fun i _ => ?_
  have h1 : ContDiff ℝ 8 fun p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ => Lf i j (p.1 - p.2) :=
    (Lf i j).contDiff.comp (contDiff_fst.sub contDiff_snd)
  exact ((Complex.reCLM.contDiff.comp h1).pow 2).add ((Complex.imCLM.contDiff.comp h1).pow 2)

/-- **A smooth step function of the distance of two matrices.** Each derivative costs a factor `s ≥ |c₁|`. -/
theorem envd_step (N : ℕ) (K : ℝ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A B : E → Matrix (Fin N) (Fin N) ℂ} {x : E}
      {D c₀ c₁ s : ℝ}, 0 ≤ D → 1 ≤ s → |c₁| ≤ s → EnvdJet A x K D → EnvdJet B x K D →
      EnvdJet (fun θ => Real.smoothTransition (c₀ - c₁ * frobNormSq (A θ - B θ))) x C (s * D) := by
  obtain ⟨C₁, hC₁, h1⟩ := envd_comp (envd_contDiff_normSq N)
    (isCompact_closedBall (0 : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ) K) K
  obtain ⟨C₂, hC₂, h2⟩ := envd_transition_bound
  have h81 : (1 : ℝ) ≤ (8 : ℕ).factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero 8)
  refine ⟨(8 : ℕ).factorial * C₂ * C₁ ^ 8, one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le h81 hC₂) (one_le_pow₀ hC₁), fun {E} _ _ {A B x D c₀ c₁ s} hD hs hc hA hB => ?_⟩
  have h3 := envd_jet_prod hA hB
  have h4 := h1 hD h3.1 (mem_closedBall_zero_iff.mpr h3.norm_le) fun j _ hj => h3.2 j hj
  have h5 := h4.const_smul (-c₁)
  set u : E → ℝ := fun θ => c₀ + -c₁ • frobNormSq (A θ - B θ) with hu
  have huc : ContDiffAt ℝ 8 u x := contDiffAt_const.add h5.1
  have hsD : 0 ≤ s * D := mul_nonneg (by linarith) hD
  have huD : ∀ j : ℕ, 1 ≤ j → j ≤ 8 → ‖iteratedFDeriv ℝ j u x‖ ≤ (C₁ * (s * D)) ^ j := by
    intro j hj1 hj
    have h6 : iteratedFDeriv ℝ j u x = iteratedFDeriv ℝ j (fun θ => -c₁ • frobNormSq (A θ - B θ)) x := by
      change iteratedFDeriv ℝ j ((fun _ => c₀) + fun θ => -c₁ • frobNormSq (A θ - B θ)) x = _
      rw [iteratedFDeriv_add_apply contDiffAt_const (h5.1.of_le (envd_order hj)),
        iteratedFDeriv_const_of_ne (by omega)]
      simp
    rw [h6]
    refine (h5.2 j hj).trans ?_
    rw [abs_neg, mul_pow, mul_pow]
    have h7 : |c₁| ≤ s ^ j := hc.trans (le_self_pow₀ hs (by omega))
    have h8 : C₁ ≤ C₁ ^ j := le_self_pow₀ hC₁ (by omega)
    calc |c₁| * C₁ * D ^ j ≤ s ^ j * C₁ ^ j * D ^ j :=
          mul_le_mul_of_nonneg_right (mul_le_mul h7 h8 (by linarith) (by positivity)) (pow_nonneg hD j)
      _ = C₁ ^ j * (s ^ j * D ^ j) := by ring
  have hsm : ContDiff ℝ 8 Real.smoothTransition := Real.smoothTransition.contDiff
  have h9 : EnvdJet (fun θ => Real.smoothTransition (u θ)) x ((8 : ℕ).factorial * C₂ * C₁ ^ 8) (s * D) := by
    refine ⟨hsm.contDiffAt.comp x huc, fun i hi => ?_⟩
    have h10 := norm_iteratedFDeriv_comp_le_at (g := Real.smoothTransition) (u := u) hsm.contDiffAt huc hi
      (C := C₂) (D := C₁ * (s * D)) (fun j hj => h2 _ j (hj.trans hi)) fun j hj1 hj => huD j hj1 (hj.trans hi)
    refine h10.trans ?_
    have h11 : (i.factorial : ℝ) ≤ (8 : ℕ).factorial := by exact_mod_cast Nat.factorial_le hi
    rw [mul_pow, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hsD i)
    exact mul_le_mul (mul_le_mul_of_nonneg_right h11 (by linarith)) (pow_le_pow_right₀ hC₁ hi) (by positivity)
      (by positivity)
  refine h9.congr (Eventually.of_forall fun θ => ?_)
  simp only [hu, smul_eq_mul]
  congr 1; ring

end Step

end PCMMassGap
