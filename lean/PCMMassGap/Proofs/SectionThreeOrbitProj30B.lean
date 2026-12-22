-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitSmooth30B
import Mathlib

/-!
# Section 3, the canonical orbit: the nearest-point projection near the identity

`exists_proj_chart`: near the identity the projected matrix is `exp(ψ(x))` with a smooth function `ψ` of the
matrix entries, and the projection error is orthogonal to the tangent space at the projected point
(`v1.tex` lines 845-852 and 1167-1178).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

variable {N : ℕ}

lemma frobNormSq_eq_sum_oc (A : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq A = ∑ i, ∑ j, ((A j i).re ^ 2 + (A j i).im ^ 2) := by
  unfold frobNormSq
  rw [frobInner_eq_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma frobNormSq_nonneg_oc (A : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ frobNormSq A := by
  rw [frobNormSq_eq_sum_oc]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity

lemma frobNormSq_add_le_oc (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (A + B) ≤ 2 * (frobNormSq A + frobNormSq B) := by
  rw [frobNormSq_eq_sum_oc, frobNormSq_eq_sum_oc, frobNormSq_eq_sum_oc, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.add_apply, Complex.add_re, Complex.add_im]
  nlinarith [sq_nonneg ((A j i).re - (B j i).re), sq_nonneg ((A j i).im - (B j i).im)]

lemma frobNormSq_neg_oc (A : Matrix (Fin N) (Fin N) ℂ) : frobNormSq (-A) = frobNormSq A := by
  rw [frobNormSq_eq_sum_oc, frobNormSq_eq_sum_oc]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp

lemma frobNormSq_matOf (x : MatIdx N → ℝ) : frobNormSq (matOf x) = ∑ k, x k ^ 2 := by
  rw [frobNormSq_eq_sum_oc, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  simp [matOf]; ring

lemma lieElt_of_mem_span {d : ℕ} {T : Fin d → Matrix (Fin N) (Fin N) ℂ}
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0) {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : X ∈ Submodule.span ℝ (Set.range T)) : lieElt T (fun a => frobInner (T a) X) = X := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hX
  have h : ∑ a, c a • T a = lieElt T c := by
    unfold lieElt
    exact Finset.sum_congr rfl fun a _ => by ext i j; simp
  rw [h]
  congr 1
  funext a
  exact frobInner_lieElt horth a c

lemma frobNormSq_lieElt {d : ℕ} {T : Fin d → Matrix (Fin N) (Fin N) ℂ}
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0) (x : Fin d → ℝ) :
    frobNormSq (lieElt T x) = ∑ a, x a ^ 2 := by
  unfold frobNormSq
  conv_lhs => rw [show lieElt T x = ∑ a, (x a : ℂ) • T a from rfl, frobInner_sum_left_oc]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [frobInner_smul_left_oc, show (∑ b, (x b : ℂ) • T b) = lieElt T x from rfl,
    frobInner_lieElt horth]
  ring

lemma mul_rho_conjTranspose_oc (M : PCMGroupRep) (g : M.G) : M.ρ g * (M.ρ g)ᴴ = 1 :=
  mul_eq_one_comm.mp (M.ρ_unitary g)

/-- The error of the projection is orthogonal to the tangent space at the projected point. -/
lemma proj_orthogonal (M : PCMGroupRep) {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hT : IsLieFrame M T) {L : ℕ} (spec : GroupObsSpec M L)
    {A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hA : ∃ g : M.G, frobNormSq (A - M.ρ g) < spec.δ ^ 2)
    (a : Fin M.dim) :
    frobInner (T a * M.ρ (spec.proj A)) (A - M.ρ (spec.proj A)) = 0 := by
  classical
  set R := M.ρ (spec.proj A) with hR
  have hnear := spec.proj_nearest A hA
  have hunit : ∀ g : M.G, frobNormSq (M.ρ g) = (M.repDim : ℝ) := fun g => frobNormSq_rho_eq_repDim M g
  have hsub : ∀ B C : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      frobNormSq (B - C) = frobNormSq B - 2 * frobInner C B + frobNormSq C := frobNormSq_sub_oc
  -- the overlap with `A` is maximal at the projected point
  have hmax : ∀ t : ℝ, frobInner (NormedSpace.exp ((t : ℂ) • T a) * R) A ≤ frobInner R A := fun t => by
    obtain ⟨g, hg⟩ := hT.exp_mem a t
    have h1 := hnear (g * spec.proj A)
    rw [hsub, hsub, hunit, hunit, map_mul, hg, ← hR] at h1
    linarith
  let _ := Matrix.linftyOpNormedRing (n := Fin M.repDim) (α := ℂ)
  let _ := Matrix.linftyOpNormedAlgebra (n := Fin M.repDim) (R := ℝ) (α := ℂ)
  let f : Matrix (Fin M.repDim) (Fin M.repDim) ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun B => frobInner (B * R) A
      map_add' := fun B C => by
        rw [add_mul, frobInner_comm_oc, frobInner_add_right_oc, frobInner_comm_oc A, frobInner_comm_oc A]
      map_smul' := fun c B => by
        have : (c • B) * R = (c : ℂ) • (B * R) := by
          rw [smul_mul_assoc]; ext i j; simp
        rw [this, frobInner_smul_left_oc]; simp }
  have hE : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • T a)) (T a) 0 := by
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (T a) (0 : ℝ)
    rw [zero_smul, NormedSpace.exp_zero, one_mul] at h1
    exact h1
  have hfE : HasDerivAt (fun t : ℝ => f (NormedSpace.exp (t • T a))) (f (T a)) 0 :=
    (LinearMap.toContinuousLinearMap f).hasFDerivAt.comp_hasDerivAt 0 hE
  have hsm : ∀ t : ℝ, t • T a = (t : ℂ) • T a := fun t => by ext i j; simp
  have hloc : IsLocalMax (fun t : ℝ => f (NormedSpace.exp (t • T a))) 0 :=
    Filter.Eventually.of_forall fun t => by
      change frobInner (NormedSpace.exp (t • T a) * R) A ≤
        frobInner (NormedSpace.exp ((0 : ℝ) • T a) * R) A
      rw [zero_smul, NormedSpace.exp_zero, one_mul, hsm]
      exact hmax t
  have h1 : frobInner (T a * R) A = 0 := hloc.hasDerivAt_eq_zero hfE
  have h2 : frobInner (T a * R) R = 0 := by
    unfold frobInner
    rw [Matrix.conjTranspose_mul, hT.skew a, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      mul_rho_conjTranspose_oc M, Matrix.one_mul, Matrix.trace_neg, Complex.neg_re, neg_eq_zero]
    have h3 : (T a).trace.re = -(T a).trace.re := by
      have h4 : ((T a)ᴴ).trace = star (T a).trace := Matrix.trace_conjTranspose _
      rw [hT.skew a, Matrix.trace_neg] at h4
      have h5 := congrArg Complex.re h4
      rw [Complex.neg_re, Complex.star_def, Complex.conj_re] at h5
      linarith
    linarith
  rw [frobInner_sub_right_oc, h1, h2, sub_zero]

/-- **The projection near the identity.** The projected matrix is `exp(ψ(x))` with a smooth `ψ`, and `ψ(x)`
solves the orthogonality equation. -/
theorem exists_proj_chart (M : PCMGroupRep) {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hT : IsLieFrame M T) {L : ℕ} (spec : GroupObsSpec M L) :
    ∃ ψ : (MatIdx M.repDim → ℝ) → Fin M.dim → ℝ, ContDiffAt ℝ (⊤ : ℕ∞) ψ 0 ∧ ψ 0 = 0 ∧
      ∀ᶠ x in nhds (0 : MatIdx M.repDim → ℝ),
        M.ρ (spec.proj (1 + matOf x)) = expMat T (ψ x) ∧ tangentError T (x, ψ x) = 0 := by
  classical
  have horth := hT.orth
  have cdf : ContDiffAt ℝ (⊤ : ℕ∞) (tangentError T)
      ((0, 0) : (MatIdx M.repDim → ℝ) × (Fin M.dim → ℝ)) := (contDiff_tangentError T).contDiffAt
  have pn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have if₂ : (fderiv ℝ (tangentError T) ((0, 0) : (MatIdx M.repDim → ℝ) × (Fin M.dim → ℝ)) ∘L
      ContinuousLinearMap.inr ℝ (MatIdx M.repDim → ℝ) (Fin M.dim → ℝ)).IsInvertible := by
    rw [fderiv_tangentError_inr horth]
    exact ⟨ContinuousLinearEquiv.neg ℝ, by ext; simp⟩
  let ψ := cdf.implicitFunction pn if₂
  refine ⟨ψ, cdf.contDiffAt_implicitFunction pn if₂, cdf.implicitFunction_apply_self pn if₂, ?_⟩
  -- near the origin the equation determines the coordinates
  have hiff := cdf.eventually_apply_eq_iff_implicitFunction pn if₂
  rw [tangentError_zero] at hiff
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hiff
  -- a chart of the group near the identity
  obtain ⟨ε', hε', hchart⟩ := cartan_local_exp_chart M T hT.skew hT.orth hT.exp_mem hT.mem_span
    (ε / 2) (half_pos hε)
  have hδ := spec.hδ_pos
  -- the entries are small
  have hsmall : ∀ᶠ x in nhds (0 : MatIdx M.repDim → ℝ),
      ∑ k, x k ^ 2 < min (spec.δ ^ 2) (ε' ^ 2 / 4) ∧ ‖x‖ < ε := by
    have h1 : Filter.Tendsto (fun x : MatIdx M.repDim → ℝ => ∑ k, x k ^ 2) (nhds 0) (nhds 0) := by
      have : Continuous fun x : MatIdx M.repDim → ℝ => ∑ k, x k ^ 2 := by fun_prop
      have h2 := this.tendsto 0
      simpa using h2
    refine (h1.eventually_lt_const (lt_min (by positivity) (by positivity))).and ?_
    have h3 := (continuous_norm (E := MatIdx M.repDim → ℝ)).tendsto 0
    rw [norm_zero] at h3
    exact h3.eventually_lt_const hε
  filter_upwards [hsmall] with x hx
  obtain ⟨hx1, hx2⟩ := hx
  set A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ := 1 + matOf x with hA
  have hA1 : frobNormSq (A - 1) = ∑ k, x k ^ 2 := by
    rw [hA, add_sub_cancel_left, frobNormSq_matOf]
  have hone : M.ρ (1 : M.G) = 1 := map_one M.ρ
  have htube : ∃ g : M.G, frobNormSq (A - M.ρ g) < spec.δ ^ 2 :=
    ⟨1, by rw [hone, hA1]; exact hx1.trans_le (min_le_left _ _)⟩
  have hnear := spec.proj_nearest A htube 1
  rw [hone, hA1] at hnear
  have hclose : frobNormSq (M.ρ (spec.proj A) - 1) < ε' ^ 2 := by
    have h1 : M.ρ (spec.proj A) - 1 = -(A - M.ρ (spec.proj A)) + (A - 1) := by abel
    rw [h1]
    refine (frobNormSq_add_le_oc _ _).trans_lt ?_
    rw [frobNormSq_neg_oc, hA1]
    have h2 := hx1.trans_le (min_le_right _ _)
    linarith
  obtain ⟨X, hXmem, hXn, hXe⟩ := hchart (spec.proj A) hclose
  let ξ : Fin M.dim → ℝ := fun a => frobInner (T a) X
  have hXξ : lieElt T ξ = X := lieElt_of_mem_span horth hXmem
  have hρ : M.ρ (spec.proj A) = expMat T ξ := by rw [hXe]; unfold expMat; rw [hXξ]
  have hξn : ‖ξ‖ < ε := by
    have h1 : ∑ a, ξ a ^ 2 < (ε / 2) ^ 2 := by rw [← frobNormSq_lieElt horth, hXξ]; exact hXn
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (half_pos hε).le).mpr fun a => ?_)
      (half_lt_self hε)
    rw [Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq ?_ (half_pos hε).le
    exact (Finset.single_le_sum (f := fun a => ξ a ^ 2) (fun a _ => sq_nonneg _)
      (Finset.mem_univ a)).trans h1.le
  have hzero : tangentError T (x, ξ) = 0 := by
    funext a
    have h1 := proj_orthogonal M hT spec htube a
    rw [hρ] at h1
    exact h1
  have hmem : ((x, ξ) : (MatIdx M.repDim → ℝ) × (Fin M.dim → ℝ)) ∈
      Metric.ball ((0, 0) : (MatIdx M.repDim → ℝ) × (Fin M.dim → ℝ)) ε := by
    rw [Metric.mem_ball, show ((0, 0) : (MatIdx M.repDim → ℝ) × (Fin M.dim → ℝ)) = 0 from rfl,
      dist_zero_right]
    exact max_lt hx2 hξn
  have hψ : ψ x = ξ := (hball _ hmem).mp hzero
  rw [hψ]
  exact ⟨hρ, hzero⟩

/-! ### The Haar density -/

/-- Minus the logarithm of the Haar density in the exponential chart. -/
noncomputable def logHaar (M : PCMGroupRep) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (x : Fin M.dim → ℝ) : ℝ := -Real.log (dexpBasisMat T (lieElt T x) 1).det

section Norm

open scoped Matrix.Norms.Operator

lemma contDiff_dexpSeries (d : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) fun A : Matrix (Fin d) (Fin d) ℝ => dexpSeries d A 1 := by
  have : CompleteSpace (Matrix (Fin d) (Fin d) ℝ) := FiniteDimensional.complete ℝ _
  let c : ℕ → ℝ := fun k => (-1) ^ k / ((k + 1).factorial : ℝ)
  have hfun : (fun A : Matrix (Fin d) (Fin d) ℝ => dexpSeries d A 1) =
      FormalMultilinearSeries.ofScalarsSum c := by
    rw [FormalMultilinearSeries.ofScalarsSum_eq_tsum]
    rfl
  have hc0 : ∀ k, c k ≠ 0 := fun k => div_ne_zero (pow_ne_zero _ (by norm_num))
    (by exact_mod_cast (k + 1).factorial_ne_zero)
  have hrad : (FormalMultilinearSeries.ofScalars (Matrix (Fin d) (Fin d) ℝ) c).radius = ⊤ := by
    refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto _ c
      (Filter.Eventually.of_forall hc0) ?_
    have h1 : ∀ k, ‖c k.succ‖ / ‖c k‖ = 1 / ((k : ℝ) + 2) := fun k => by
      simp only [c, norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_natCast]
      have h2 : ((k + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (k + 1).factorial_ne_zero
      rw [Nat.succ_eq_add_one, Nat.factorial_succ (k + 1)]
      push_cast
      have h3 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
      have h4 : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring
    simp only [h1]
    have h5 : Filter.Tendsto (fun k : ℕ => (k : ℝ) + 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simp only [one_div]
    exact h5.inv_tendsto_atTop
  rw [hfun]
  refine contDiff_iff_contDiffAt.mpr fun A => ?_
  have h2 := (FormalMultilinearSeries.ofScalars (Matrix (Fin d) (Fin d) ℝ) c).hasFPowerSeriesOnBall
    (by rw [hrad]; exact ENNReal.coe_lt_top (r := 0))
  have h3 : AnalyticAt ℝ (FormalMultilinearSeries.ofScalars (Matrix (Fin d) (Fin d) ℝ) c).sum A :=
    h2.analyticAt_of_mem (by rw [hrad]; simp)
  exact h3.contDiffAt

/-- An entry of a real matrix is a smooth function of the matrix. -/
lemma contDiff_entry_real {d : ℕ} (i j : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun A : Matrix (Fin d) (Fin d) ℝ => A i j) := by
  let f : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun A => A i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (LinearMap.toContinuousLinearMap f).contDiff

lemma contDiff_det {d : ℕ} : ContDiff ℝ (⊤ : ℕ∞) (fun A : Matrix (Fin d) (Fin d) ℝ => A.det) := by
  simp only [Matrix.det_apply]
  refine ContDiff.sum fun σ _ => ContDiff.const_smul _ (contDiff_prod fun i _ => ?_)
  exact contDiff_entry_real _ _

/-- The adjoint matrix is linear in the coordinates. -/
lemma contDiff_adBasisMat (M : PCMGroupRep) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) fun x : Fin M.dim → ℝ => adBasisMat T (lieElt T x) := by
  let f : (Fin M.dim → ℝ) →ₗ[ℝ] Matrix (Fin M.dim) (Fin M.dim) ℝ :=
    { toFun := fun x => ∑ c, x c • adBasisMat T (T c)
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by simp [Finset.smul_sum, mul_smul] }
  have hf : (fun x : Fin M.dim → ℝ => adBasisMat T (lieElt T x)) = f := by
    funext x
    ext a b
    change frobInner (T a) (matAd (lieElt T x) (T b)) = (∑ c, x c • adBasisMat T (T c)) a b
    have h1 : matAd (lieElt T x) (T b) = ∑ c, (x c : ℂ) • matAd (T c) (T b) := by
      unfold matAd lieElt
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => by
        rw [smul_mul_assoc, mul_smul_comm, smul_sub]
    rw [h1, frobInner_sum_right_oc, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [frobInner_smul_right_oc, Matrix.smul_apply, smul_eq_mul]
    rfl
  rw [hf]
  exact (LinearMap.toContinuousLinearMap f).contDiff

lemma dexpSeries_zero (d : ℕ) : dexpSeries d 0 1 = 1 := by
  unfold dexpSeries
  have h : ∀ k : ℕ, k ≠ 0 → ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) •
      (0 : Matrix (Fin d) (Fin d) ℝ) ^ k = 0 := fun k hk => by rw [zero_pow hk, smul_zero]
  rw [tsum_eq_single 0 h]
  simp

lemma adBasisMat_zero (M : PCMGroupRep) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    adBasisMat T (0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) = 0 := by
  ext a b
  change frobInner (T a) (matAd 0 (T b)) = 0
  unfold matAd frobInner
  simp

lemma lieElt_zero {d N : ℕ} (T : Fin d → Matrix (Fin N) (Fin N) ℂ) : lieElt T 0 = 0 := by
  unfold lieElt; simp

lemma det_dexp_zero (M : PCMGroupRep) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    (dexpBasisMat T (lieElt T 0) 1).det = 1 := by
  unfold dexpBasisMat
  rw [lieElt_zero, adBasisMat_zero, dexpSeries_zero, Matrix.det_one]

/-- The Haar density is smooth near the identity. -/
lemma contDiffAt_logHaar (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (logHaar M T) 0 := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun x : Fin M.dim → ℝ => dexpSeries M.dim (adBasisMat T (lieElt T x)) 1 :=
    (contDiff_dexpSeries M.dim).comp (contDiff_adBasisMat M T)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun x : Fin M.dim → ℝ => (dexpBasisMat T (lieElt T x) 1).det :=
    contDiff_det.comp h1
  exact (h2.contDiffAt.log (by rw [det_dexp_zero]; exact one_ne_zero)).neg

end Norm

lemma logHaar_zero (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : logHaar M T 0 = 0 := by
  unfold logHaar; rw [det_dexp_zero, Real.log_one, neg_zero]

/-! ### Taylor polynomials of the smooth maps -/

lemma hasPoly_expMat {d N : ℕ} (T : Fin d → Matrix (Fin N) (Fin N) ℂ) (J : ℕ) (k : MatIdx N) :
    HasPoly J fun x : Fin d → ℝ => matCoord (expMat T x) k := by
  refine hasPoly_of_contDiffAt ?_
  have h : ContDiff ℝ (⊤ : ℕ∞) fun x : Fin d → ℝ => matCoord (expMat T x) k := by
    let _ := Matrix.linftyOpNormedRing (n := Fin N) (α := ℂ)
    let _ := Matrix.linftyOpNormedAlgebra (n := Fin N) (R := ℝ) (α := ℂ)
    have h1 : ContDiff ℝ (⊤ : ℕ∞) fun x : Fin d → ℝ => expMat T x k.1 k.2.1 :=
      (contDiff_entry k.1 k.2.1).comp (contDiff_expMat T)
    unfold matCoord
    split_ifs
    · exact Complex.imCLM.contDiff.comp h1
    · exact Complex.reCLM.contDiff.comp h1
  exact h.contDiffAt.of_le (by exact_mod_cast le_top)

lemma hasPoly_logHaar (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (J : ℕ) : HasPoly J (logHaar M T) :=
  hasPoly_of_contDiffAt ((contDiffAt_logHaar M T).of_le (by exact_mod_cast le_top))

lemma hasPoly_proj (M : PCMGroupRep) {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hT : IsLieFrame M T) {L : ℕ} (spec : GroupObsSpec M L) (J : ℕ) (k : MatIdx M.repDim) :
    HasPoly J fun x : MatIdx M.repDim → ℝ => matCoord (M.ρ (spec.proj (1 + matOf x))) k := by
  refine hasPoly_of_contDiffAt ?_
  obtain ⟨ψ, h1, h2, h3⟩ := exists_proj_chart M hT spec
  have h : ContDiff ℝ (⊤ : ℕ∞) fun x : Fin M.dim → ℝ => matCoord (expMat T x) k := by
    let _ := Matrix.linftyOpNormedRing (n := Fin M.repDim) (α := ℂ)
    let _ := Matrix.linftyOpNormedAlgebra (n := Fin M.repDim) (R := ℝ) (α := ℂ)
    have h1 : ContDiff ℝ (⊤ : ℕ∞) fun x : Fin M.dim → ℝ => expMat T x k.1 k.2.1 :=
      (contDiff_entry k.1 k.2.1).comp (contDiff_expMat T)
    unfold matCoord
    split_ifs
    · exact Complex.imCLM.contDiff.comp h1
    · exact Complex.reCLM.contDiff.comp h1
  have h4 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => matCoord (expMat T (ψ x)) k) 0 :=
    h.contDiffAt.comp 0 h1
  have h5 := h4.congr_of_eventuallyEq (f₁ := fun x : MatIdx M.repDim → ℝ =>
    matCoord (M.ρ (spec.proj (1 + matOf x))) k) (h3.mono fun x hx => by simp only [hx.1])
  exact h5.of_le (by exact_mod_cast le_top)

end PCMMassGap
