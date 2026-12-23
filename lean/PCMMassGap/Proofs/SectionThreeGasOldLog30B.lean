-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasOldBase30B
public import PCMMassGap.Proofs.SectionThreeExtractSplit30B
public import PCMMassGap.Proofs.SectionThreeReserveSel30B
import Mathlib

/-!
# Section 3, the gas of one step: logarithms of products of exponentials

The logarithm of `exp a exp b exp(-c) exp(-d)` is `a + b - c - d` up to second order, with eight derivatives. The
same for the coordinates of a ratio of two spins.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ContDiff Topology
open Classical Filter
open LogCurve

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

lemma old_chord_continuous (M : PCMGroupRep) : Continuous fun g : M.G => M.chordDist g 1 := by
  unfold PCMGroupRep.chordDist frobNormSq frobInner
  have h1 : Continuous fun g : M.G => M.ρ g - M.ρ 1 := M.ρ_continuous.sub continuous_const
  exact Real.continuous_sqrt.comp (Complex.continuous_re.comp
    ((h1.matrix_conjTranspose.matrix_mul h1).matrix_trace))

lemma old_chord_eq_one {g : M.G} (h : M.chordDist g 1 = 0) : g = 1 := by
  have h1 := chordDist_sq_def M g 1
  rw [h, zero_pow two_ne_zero] at h1
  exact M.ρ_faithful (sub_eq_zero.mp (eq_zero_of_fnormSq_zero h1.symm))

/-- Small chords are a basis of neighborhoods of `1`. -/
lemma old_nhds_chord {U : Set M.G} (hU : U ∈ 𝓝 (1 : M.G)) : ∃ r : ℝ, 0 < r ∧ ∀ g, M.chordDist g 1 ≤ r → g ∈ U := by
  obtain ⟨W, hWU, hWo, hW1⟩ := mem_nhds_iff.mp hU
  have hcomp : IsCompact (Wᶜ) := hWo.isClosed_compl.isCompact
  by_cases h : (Wᶜ).Nonempty
  · obtain ⟨g₀, hg₀, hmin⟩ := hcomp.exists_isMinOn h (old_chord_continuous M).continuousOn
    have hmin' : ∀ g ∈ Wᶜ, M.chordDist g₀ 1 ≤ M.chordDist g 1 := isMinOn_iff.mp hmin
    have hpos : 0 < M.chordDist g₀ 1 := by
      refine lt_of_le_of_ne (chordDist_nonneg_def M _ _) fun h0 => hg₀ ?_
      rw [old_chord_eq_one h0.symm]; exact hW1
    refine ⟨M.chordDist g₀ 1 / 2, half_pos hpos, fun g hg => hWU ?_⟩
    by_contra hgW
    have h1 := hmin' g hgW
    linarith
  · refine ⟨1, one_pos, fun g _ => hWU ?_⟩
    by_contra hg
    exact h ⟨g, hg⟩

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ### 1. Tools -/

/-- The derivative of a function of two variables from its derivatives along the axes. -/
lemma old_fderiv_axes {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] {f : F × G → H} (hf : DifferentiableAt ℝ f 0)
    {A : F →L[ℝ] H} {B : G →L[ℝ] H} (hA : HasFDerivAt (fun x => f (x, 0)) A 0)
    (hB : HasFDerivAt (fun y => f (0, y)) B 0) : HasFDerivAt f (A.coprod B) 0 := by
  have h := hf.hasFDerivAt
  have h1 : HasFDerivAt (fun x => f (x, 0)) ((fderiv ℝ f 0).comp (ContinuousLinearMap.inl ℝ F G)) 0 :=
    HasFDerivAt.comp (0 : F) (by exact h) (ContinuousLinearMap.inl ℝ F G).hasFDerivAt
  have h2 : HasFDerivAt (fun y => f (0, y)) ((fderiv ℝ f 0).comp (ContinuousLinearMap.inr ℝ F G)) 0 :=
    HasFDerivAt.comp (0 : G) (by exact h) (ContinuousLinearMap.inr ℝ F G).hasFDerivAt
  have h3 : fderiv ℝ f 0 = A.coprod B := by
    refine ContinuousLinearMap.prod_ext ?_ ?_
    · rw [ContinuousLinearMap.coprod_comp_inl]; exact h1.unique hA
    · rw [ContinuousLinearMap.coprod_comp_inr]; exact h2.unique hB
  rwa [h3] at h

/-- From Euclidean to plain coordinates. -/
noncomputable def oldFlat (M : PCMGroupRep) : OldV M →L[ℝ] (Fin M.dim → ℝ) :=
  (EuclideanSpace.equiv (Fin M.dim) ℝ : OldV M →L[ℝ] (Fin M.dim → ℝ))

/-- From plain to Euclidean coordinates. -/
noncomputable def oldLift (M : PCMGroupRep) : (Fin M.dim → ℝ) →L[ℝ] OldV M :=
  ((EuclideanSpace.equiv (Fin M.dim) ℝ).symm : (Fin M.dim → ℝ) →L[ℝ] OldV M)

lemma old_flat_apply (y : OldV M) : oldFlat M y = (y : Fin M.dim → ℝ) := rfl
lemma old_lift_apply (y : Fin M.dim → ℝ) : oldLift M y = WithLp.toLp 2 y := rfl

/-- The matrix of `exp y`, as a smooth function. -/
noncomputable def oldMat (T : Fin M.dim → Mat M) (y : OldV M) : Mat M := NormedSpace.exp (lieL T (oldFlat M y))

lemma old_mat_smooth (T : Fin M.dim → Mat M) : ContDiff ℝ 8 (oldMat T) :=
  (contDiff_expMat.of_le le_top).comp ((lieL T).contDiff.comp (oldFlat M).contDiff)

lemma old_mat_eq (hT : IsLieFrame M T) (y : OldV M) : oldMat T y = M.ρ (expG M T y) := (rho_expG hT _).symm

lemma old_mat_neg (hT : IsLieFrame M T) (y : OldV M) : oldMat T (-y) = M.ρ (expG M T y)⁻¹ := by
  rw [rho_inv_expG hT]; unfold oldMat; rw [map_neg]; rfl

lemma old_expG_zero : expG M T (0 : OldV M) = 1 := expG_zero M T

/-! ### 2. Four factors -/

/-- The logarithm of `exp a exp b exp(-c) exp(-d)`. -/
noncomputable def oldLogFour (ch : LieChart M T) (p : (OldV M × OldV M) × (OldV M × OldV M)) : OldV M :=
  WithLp.toLp 2 (ch.psi (expG M T p.1.1 * expG M T p.1.2 * (expG M T p.2.1)⁻¹ * (expG M T p.2.2)⁻¹))

lemma old_log_axis (ch : LieChart M T) :
    ∀ᶠ y : OldV M in 𝓝 0, (WithLp.toLp 2 (ch.psi (expG M T y)) : OldV M) = y := by
  have h1 : ∀ᶠ y : OldV M in 𝓝 0, oldFlat M y ∈ Metric.ball (0 : Fin M.dim → ℝ) ch.r₀ := by
    refine (oldFlat M).continuous.continuousAt.eventually_mem ?_
    rw [map_zero]; exact Metric.ball_mem_nhds _ ch.r₀_pos
  filter_upwards [h1] with y hy
  have h2 := (ch.psi_exp _ hy).2
  rw [old_flat_apply] at h2
  rw [h2]

lemma old_log_axis_inv (hT : IsLieFrame M T) (ch : LieChart M T) :
    ∀ᶠ y : OldV M in 𝓝 0, (WithLp.toLp 2 (ch.psi (expG M T y)⁻¹) : OldV M) = -y := by
  have h1 : Tendsto (fun y : OldV M => -y) (𝓝 0) (𝓝 0) := by
    have := (continuous_neg (G := OldV M)).tendsto 0
    rwa [neg_zero] at this
  filter_upwards [h1.eventually (old_log_axis ch)] with y hy
  rw [← Extract.expG_neg hT]
  exact hy

lemma old_log_four_smooth (hT : IsLieFrame M T) (ch : LieChart M T) :
    ContDiffAt ℝ 8 (oldLogFour ch) 0 ∧
      ∀ᶠ p in 𝓝 (0 : (OldV M × OldV M) × (OldV M × OldV M)), expG M T (oldLogFour ch p) =
        expG M T p.1.1 * expG M T p.1.2 * (expG M T p.2.1)⁻¹ * (expG M T p.2.2)⁻¹ := by
  obtain ⟨F, hF, hFe⟩ := exists_smooth_log hT ch
  let γ : (OldV M × OldV M) × (OldV M × OldV M) → M.G := fun p =>
    expG M T p.1.1 * expG M T p.1.2 * (expG M T p.2.1)⁻¹ * (expG M T p.2.2)⁻¹
  have hec : Continuous fun y : OldV M => expG M T y := ch.exp_cont.comp (oldFlat M).continuous
  have hγc : Continuous γ :=
    (((hec.comp (continuous_fst.comp continuous_fst)).mul (hec.comp (continuous_snd.comp continuous_fst))).mul
      (hec.comp (continuous_fst.comp continuous_snd)).inv).mul (hec.comp (continuous_snd.comp continuous_snd)).inv
  have hγ0 : γ 0 = 1 := by
    simp only [γ, Prod.fst_zero, Prod.snd_zero, old_expG_zero, mul_one, inv_one]
  let mat : (OldV M × OldV M) × (OldV M × OldV M) → Mat M := fun p =>
    oldMat T p.1.1 * oldMat T p.1.2 * oldMat T (-p.2.1) * oldMat T (-p.2.2)
  have hmat : ContDiff ℝ 8 mat :=
    ((((old_mat_smooth T).comp (contDiff_fst.comp contDiff_fst)).mul
      ((old_mat_smooth T).comp (contDiff_snd.comp contDiff_fst))).mul
        ((old_mat_smooth T).comp (contDiff_fst.comp contDiff_snd).neg)).mul
          ((old_mat_smooth T).comp (contDiff_snd.comp contDiff_snd).neg)
  have hmatγ : ∀ p, M.ρ (γ p) = mat p := fun p => by
    change M.ρ (expG M T p.1.1 * expG M T p.1.2 * (expG M T p.2.1)⁻¹ * (expG M T p.2.2)⁻¹) =
      oldMat T p.1.1 * oldMat T p.1.2 * oldMat T (-p.2.1) * oldMat T (-p.2.2)
    rw [map_mul, map_mul, map_mul, old_mat_eq hT, old_mat_eq hT, old_mat_neg hT, old_mat_neg hT]
  have hmat0 : mat 0 = 1 := by rw [← hmatγ, hγ0, map_one]
  have h1 : Tendsto γ (𝓝 0) (𝓝 1) := by rw [← hγ0]; exact hγc.continuousAt
  constructor
  · have hev : ∀ᶠ p in 𝓝 0, oldLogFour ch p = oldLift M (F (mat p)) := by
      filter_upwards [h1.eventually hFe] with p hp
      rw [← hmatγ, ← hp]; rfl
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    refine (oldLift M).contDiff.contDiffAt.comp (0 : (OldV M × OldV M) × (OldV M × OldV M))
      (ContDiffAt.comp (0 : (OldV M × OldV M) × (OldV M × OldV M)) ?_ hmat.contDiffAt)
    rw [hmat0]; exact hF
  · filter_upwards [h1.eventually (ch.W₀_open.mem_nhds ch.one_mem)] with p hp
    exact (ch.exp_psi _ hp).2

/-- The linear part `a + b - c - d`. -/
noncomputable def oldLinFour (M : PCMGroupRep) : (OldV M × OldV M) × (OldV M × OldV M) →L[ℝ] OldV M :=
  ((ContinuousLinearMap.id ℝ (OldV M)).coprod (ContinuousLinearMap.id ℝ (OldV M))).coprod
    ((-ContinuousLinearMap.id ℝ (OldV M)).coprod (-ContinuousLinearMap.id ℝ (OldV M)))

lemma old_lin_four_apply (p : (OldV M × OldV M) × (OldV M × OldV M)) :
    oldLinFour M p = p.1.1 + p.1.2 - (p.2.1 + p.2.2) := by
  simp only [oldLinFour, ContinuousLinearMap.coprod_apply, ContinuousLinearMap.id_apply, _root_.neg_apply]
  abel

lemma old_log_four_deriv (hT : IsLieFrame M T) (ch : LieChart M T) :
    HasFDerivAt (oldLogFour ch) (oldLinFour M) 0 := by
  have hs := (old_log_four_smooth hT ch).1
  have hd : DifferentiableAt ℝ (oldLogFour ch) 0 := hs.differentiableAt (by norm_num)
  have e1 : ∀ q : OldV M × OldV M, oldLogFour ch (q, 0) = WithLp.toLp 2 (ch.psi (expG M T q.1 * expG M T q.2)) :=
    fun q => by simp only [oldLogFour, Prod.fst_zero, Prod.snd_zero, old_expG_zero, inv_one, mul_one]
  have e2 : ∀ q : OldV M × OldV M, oldLogFour ch (0, q) =
      WithLp.toLp 2 (ch.psi ((expG M T q.1)⁻¹ * (expG M T q.2)⁻¹)) :=
    fun q => by simp only [oldLogFour, Prod.fst_zero, Prod.snd_zero, old_expG_zero, one_mul]
  have hid : HasFDerivAt (fun y : OldV M => y) (ContinuousLinearMap.id ℝ (OldV M)) 0 := hasFDerivAt_id 0
  have hneg : HasFDerivAt (fun y : OldV M => -y) (-ContinuousLinearMap.id ℝ (OldV M)) 0 := (hasFDerivAt_id 0).neg
  have hd1 : DifferentiableAt ℝ (fun q => oldLogFour ch (q, 0)) 0 :=
    DifferentiableAt.comp (g := oldLogFour ch) (0 : OldV M × OldV M) (by exact hd)
      (ContinuousLinearMap.inl ℝ (OldV M × OldV M) (OldV M × OldV M)).differentiableAt
  have hd2 : DifferentiableAt ℝ (fun q => oldLogFour ch (0, q)) 0 :=
    DifferentiableAt.comp (g := oldLogFour ch) (0 : OldV M × OldV M) (by exact hd)
      (ContinuousLinearMap.inr ℝ (OldV M × OldV M) (OldV M × OldV M)).differentiableAt
  refine old_fderiv_axes hd (old_fderiv_axes hd1 ?_ ?_) (old_fderiv_axes hd2 ?_ ?_)
  · refine hid.congr_of_eventuallyEq ?_
    filter_upwards [old_log_axis ch] with y hy
    rw [e1]; simp only [old_expG_zero, mul_one]; exact hy
  · refine hid.congr_of_eventuallyEq ?_
    filter_upwards [old_log_axis ch] with y hy
    rw [e1]; simp only [old_expG_zero, one_mul]; exact hy
  · refine hneg.congr_of_eventuallyEq ?_
    filter_upwards [old_log_axis_inv hT ch] with y hy
    rw [e2]; simp only [old_expG_zero, inv_one, mul_one]; exact hy
  · refine hneg.congr_of_eventuallyEq ?_
    filter_upwards [old_log_axis_inv hT ch] with y hy
    rw [e2]; simp only [old_expG_zero, inv_one, one_mul]; exact hy

lemma old_ball_of {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} (hf : ContDiffAt ℝ 8 f 0) {P : F → Prop} (hP : ∀ᶠ p in 𝓝 (0 : F), P p) :
    ∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ 8 f (Metric.ball 0 r) ∧ ∀ p ∈ Metric.ball (0 : F) r, P p := by
  obtain ⟨U, hUo, hU0, hU⟩ := exists_isOpen_contDiffOn hf
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hUo.mem_nhds hU0) hP)
  exact ⟨r, hr, hU.mono fun p hp => (hrU hp).1, fun p hp => (hrU hp).2⟩

/-- Four small curves in a function that is linear up to second order. -/
lemma old_four_quad {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {Λ : (V × V) × (V × V) → V} {Lin : (V × V) × (V × V) →L[ℝ] V} (hs : ContDiffAt ℝ 8 Λ 0) (h0 : Λ 0 = 0)
    (hd : HasFDerivAt Λ Lin 0) {P : (V × V) × (V × V) → Prop} (hP : ∀ᶠ p in 𝓝 0, P p) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ 1 ∧ 1 ≤ C ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E)
      (a b c d : E → V) (S : ℝ), 0 < S → S ≤ r → OldSm a x S → OldSm b x S → OldSm c x S → OldSm d x S →
      OldSm (fun θ => Λ ((a θ, b θ), (c θ, d θ)) - Lin ((a θ, b θ), (c θ, d θ))) x (C * S ^ 2) ∧
        ∀ᶠ θ in 𝓝 x, P ((a θ, b θ), (c θ, d θ)) := by
  obtain ⟨r, hr, hsm, hlog⟩ := old_ball_of hs hP
  have hΨ : ContDiffOn ℝ 8 (fun p => Λ p - Lin p) (Metric.ball 0 r) := hsm.sub Lin.contDiff.contDiffOn
  obtain ⟨C, ρ, hC, hρ, hρ1, hρr, hq⟩ := old_sm_quad hr hΨ (by simp only [h0, map_zero, sub_zero])
    (by
      have h1 : HasFDerivAt (fun p => Λ p - Lin p) (Lin - Lin) 0 := hd.sub Lin.hasFDerivAt
      rw [h1.fderiv, sub_self])
  refine ⟨ρ, C, hρ, hρ1, hC, fun {E} _ _ x a b c d S hS hSρ ha hb hc hd => ?_⟩
  have hp := (ha.prodMk hb).prodMk (hc.prodMk hd)
  refine ⟨hq _ x S hS hSρ hp, ?_⟩
  have h1 : ∀ᶠ θ in 𝓝 x, ((a θ, b θ), (c θ, d θ)) ∈ Metric.ball (0 : (V × V) × (V × V)) r := by
    refine hp.1.continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds ?_)
    rw [mem_ball_zero_iff]
    have := hp.norm_le
    linarith
  filter_upwards [h1] with θ hθ
  exact hlog _ hθ

/-- **Logarithm of four factors.** -/
theorem old_exp_four (hT : IsLieFrame M T) : ∃ r C : ℝ, 0 < r ∧ r ≤ 1 ∧ 1 ≤ C ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) (a b c d : E → OldV M) (S : ℝ), 0 < S → S ≤ r →
      OldSm a x S → OldSm b x S → OldSm c x S → OldSm d x S →
      ∃ y : E → OldV M, OldSm (fun θ => y θ - (a θ + b θ - (c θ + d θ))) x (C * S ^ 2) ∧
        (a x = d x → b x = c x → y x = 0) ∧ ∀ᶠ θ in 𝓝 x, expG M T (y θ) =
          expG M T (a θ) * expG M T (b θ) * (expG M T (c θ))⁻¹ * (expG M T (d θ))⁻¹ := by
  obtain ⟨ch⟩ := exists_lieChart hT
  obtain ⟨hs, he⟩ := old_log_four_smooth hT ch
  have h0 : oldLogFour ch 0 = 0 := by
    have h1 := (old_log_axis ch).self_of_nhds
    simp only [oldLogFour, Prod.fst_zero, Prod.snd_zero, old_expG_zero, mul_one, inv_one] at h1 ⊢
    exact h1
  obtain ⟨r, C, hr, hr1, hC, hq⟩ := old_four_quad hs h0 (old_log_four_deriv hT ch) he
  refine ⟨r, C, hr, hr1, hC, fun {E} _ _ x a b c d S hS hSr ha hb hc hd => ?_⟩
  obtain ⟨h1, h2⟩ := hq x a b c d S hS hSr ha hb hc hd
  refine ⟨fun θ => oldLogFour ch ((a θ, b θ), (c θ, d θ)), ?_, fun e1 e2 => ?_, h2⟩
  swap
  · have h3 : oldLogFour ch ((a x, b x), (c x, d x)) = oldLogFour ch 0 := by
      simp only [oldLogFour, e1, e2, mul_inv_cancel_right, mul_inv_cancel, Prod.fst_zero, Prod.snd_zero,
        old_expG_zero, mul_one, inv_one]
    exact h3.trans h0
  refine h1.congr (Eventually.of_forall fun θ => ?_)
  simp only [old_lin_four_apply]

/-! ### 3. Ratios -/

/-- **Coordinates of a ratio.** -/
theorem old_ratio (hT : IsLieFrame M T) : ∃ r C : ℝ, 0 < r ∧ r ≤ 1 ∧ 1 ≤ C ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) (a b : E → OldV M) (S : ℝ), 0 < S → S ≤ r →
      OldSm a x S → OldSm b x S →
      OldSm (fun θ => (WithLp.toLp 2 (ratioVec T (expG M T (a θ)) (expG M T (b θ))) : OldV M) -
        WithLp.toLp 2 (ratioVec T 1 1) - (a θ - b θ)) x (C * S ^ 2) := by
  let f : OldV M × OldV M → OldV M := fun p => oldLift M (coordL T (oldMat T p.1 * oldMat T (-p.2)))
  have hf : ContDiff ℝ 8 f := (oldLift M).contDiff.comp ((coordL T).contDiff.comp
    (((old_mat_smooth T).comp contDiff_fst).mul ((old_mat_smooth T).comp contDiff_snd.neg)))
  have hfe : ∀ p : OldV M × OldV M, f p = WithLp.toLp 2 (ratioVec T (expG M T p.1) (expG M T p.2)) := fun p => by
    change WithLp.toLp 2 _ = _
    congr 1
    funext j
    rw [coordL_apply, old_mat_eq hT, old_mat_neg hT]
    unfold ratioVec
    rw [Extract.rho_star]
  have hm0 : oldMat T 0 = 1 := by unfold oldMat; rw [map_zero, map_zero, NormedSpace.exp_zero]
  have hax : HasFDerivAt (fun y : OldV M => oldLift M (coordL T (oldMat T y))) (ContinuousLinearMap.id ℝ (OldV M)) 0 := by
    have h1 : HasFDerivAt (expCoord T) (ContinuousLinearMap.id ℝ (Fin M.dim → ℝ)) (oldFlat M 0) := by
      rw [map_zero]; exact hasFDerivAt_expCoord hT
    have h2 := ((oldLift M).hasFDerivAt.comp (0 : OldV M) (h1.comp (0 : OldV M) (oldFlat M).hasFDerivAt)).add_const
      (oldLift M (coordL T 1))
    refine (h2.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    · ext y j; rfl
    · change _ = oldLift M (coordL T (oldMat T y - 1)) + _
      rw [← map_add, ← map_add, sub_add_cancel]
  have hd : HasFDerivAt f ((ContinuousLinearMap.id ℝ (OldV M)).coprod (-ContinuousLinearMap.id ℝ (OldV M))) 0 := by
    refine old_fderiv_axes (hf.contDiffAt.differentiableAt (by norm_num)) ?_ ?_
    · refine hax.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      simp only [f, neg_zero, hm0, mul_one]
    · have h1 : HasFDerivAt (fun y : OldV M => oldLift M (coordL T (oldMat T y))) (ContinuousLinearMap.id ℝ (OldV M))
          (-(0 : OldV M)) := by rw [neg_zero]; exact hax
      have h2 := HasFDerivAt.comp (0 : OldV M) h1 ((hasFDerivAt_id (𝕜 := ℝ) (0 : OldV M)).neg)
      refine (h2.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      · ext y j; rfl
      · simp only [f, hm0, one_mul, Function.comp]
  have hΨ : ContDiffOn ℝ 8 (fun p : OldV M × OldV M => f p - WithLp.toLp 2 (ratioVec T 1 1) - (p.1 - p.2))
      (Metric.ball 0 1) := ((hf.sub contDiff_const).sub (contDiff_fst.sub contDiff_snd)).contDiffOn
  obtain ⟨C, ρ, hC, hρ, hρ1, -, hq⟩ := old_sm_quad one_pos hΨ
    (by simp only [hfe, Prod.fst_zero, Prod.snd_zero, old_expG_zero, sub_self])
    (by
      have h1 := (hd.sub_const (WithLp.toLp 2 (ratioVec T 1 1))).sub
        ((ContinuousLinearMap.fst ℝ (OldV M) (OldV M)).hasFDerivAt.sub
          (ContinuousLinearMap.snd ℝ (OldV M) (OldV M)).hasFDerivAt)
      refine (HasFDerivAt.fderiv h1).trans ?_
      ext p j
      · simp
      · simp)
  refine ⟨ρ, C, hρ, hρ1, hC, fun {E} _ _ x a b S hS hSρ ha hb => ?_⟩
  refine (hq _ x S hS hSρ (ha.prodMk hb)).congr (Eventually.of_forall fun θ => ?_)
  simp only [hfe]

/-! ### 4. The logarithm near `1`, Lipschitz bounds -/

lemma old_entry_le (A : Mat M) (i j : Fin M.repDim) : ‖A i j‖ ≤ fnorm A := by
  unfold fnorm
  rw [frobNormSq_eq_sum_normSq]
  refine Real.le_sqrt_of_sq_le ?_
  rw [← Complex.normSq_eq_norm_sq]
  have h1 := Finset.single_le_sum (f := fun i => Complex.normSq (A i j)) (fun i _ => Complex.normSq_nonneg _)
    (Finset.mem_univ i)
  exact h1.trans (Finset.single_le_sum (f := fun j => ∑ i, Complex.normSq (A i j))
    (fun j _ => Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ j))

lemma old_norm_le_fnorm (A : Mat M) : ‖A‖ ≤ M.repDim * fnorm A := by
  rw [Matrix.linfty_opNorm_def]
  have h1 : (Finset.univ.sup fun i => ∑ j, ‖A i j‖₊) ≤ (⟨M.repDim * fnorm A, by
      have := fnorm_nonneg A; positivity⟩ : NNReal) := by
    refine Finset.sup_le fun i _ => NNReal.coe_le_coe.mp ?_
    rw [NNReal.coe_sum]
    change ∑ j, ‖A i j‖ ≤ M.repDim * fnorm A
    calc ∑ j, ‖A i j‖ ≤ ∑ _j : Fin M.repDim, fnorm A := Finset.sum_le_sum fun j _ => old_entry_le A i j
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact_mod_cast h1

lemma old_fnorm_le_norm (A : Mat M) : fnorm A ≤ M.repDim * ‖A‖ := by
  have h1 : ∀ i j, ‖A i j‖ ≤ ‖A‖ := fun i j => by
    rw [Matrix.linfty_opNorm_def]
    have h2 : ‖A i j‖₊ ≤ Finset.univ.sup fun i => ∑ j, ‖A i j‖₊ :=
      (Finset.single_le_sum (f := fun j => ‖A i j‖₊) (fun _ _ => bot_le) (Finset.mem_univ j)).trans
        (Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ i))
    exact_mod_cast h2
  refine fnorm_le_of_sq_le (by positivity) ?_
  rw [frobNormSq_eq_sum_normSq]
  calc _ ≤ ∑ _j : Fin M.repDim, ∑ _i : Fin M.repDim, ‖A‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => by
          rw [Complex.normSq_eq_norm_sq]; exact pow_le_pow_left₀ (norm_nonneg _) (h1 i j) 2
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Logarithm of a group element near `1`.** -/
theorem old_log (hT : IsLieFrame M T) : ∃ r C : ℝ, 0 < r ∧ 1 ≤ C ∧ ∃ lg : M.G → OldV M, lg 1 = 0 ∧
    (∀ g, M.chordDist g 1 ≤ r → expG M T (lg g) = g) ∧
    ∀ g g', M.chordDist g 1 ≤ r → M.chordDist g' 1 ≤ r → ‖lg g - lg g'‖ ≤ C * M.chordDist g g' := by
  obtain ⟨ch⟩ := exists_lieChart hT
  obtain ⟨F, hF, hFe⟩ := exists_smooth_log hT ch
  obtain ⟨κ, s, hs, hLip⟩ := (hF.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 8)).exists_lipschitzOnWith
  have hρ : Tendsto (fun g : M.G => M.ρ g) (𝓝 1) (𝓝 1) := by
    have := M.ρ_continuous.tendsto 1
    rwa [map_one] at this
  have hU : {g : M.G | g ∈ ch.W₀ ∧ ch.psi g = F (M.ρ g) ∧ M.ρ g ∈ s} ∈ 𝓝 (1 : M.G) := by
    filter_upwards [ch.W₀_open.mem_nhds ch.one_mem, hFe, hρ.eventually hs] with g h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨r, hr, hrU⟩ := old_nhds_chord hU
  refine ⟨r, 1 + ‖oldLift M‖ * (κ * M.repDim), hr, le_add_of_nonneg_right (by positivity),
    fun g => oldLift M (ch.psi g), ?_, fun g hg => (ch.exp_psi g (hrU g hg).1).2, fun g g' hg hg' => ?_⟩
  · have h1 := (ch.psi_exp 0 (Metric.mem_ball_self ch.r₀_pos)).2
    rw [expG_zero] at h1
    simp only [h1, map_zero]
  · obtain ⟨-, h1, h2⟩ := hrU g hg
    obtain ⟨-, h1', h2'⟩ := hrU g' hg'
    have h3 := hLip.dist_le_mul _ h2 _ h2'
    rw [dist_eq_norm, dist_eq_norm] at h3
    have h4 : 0 ≤ M.chordDist g g' := chordDist_nonneg_def M _ _
    calc ‖oldLift M (ch.psi g) - oldLift M (ch.psi g')‖ ≤ ‖oldLift M‖ * ‖ch.psi g - ch.psi g'‖ := by
          rw [← map_sub]; exact (oldLift M).le_opNorm _
      _ ≤ ‖oldLift M‖ * (κ * (M.repDim * M.chordDist g g')) := by
          rw [h1, h1']
          refine mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left ?_ κ.coe_nonneg)) (norm_nonneg _)
          exact old_norm_le_fnorm _
      _ ≤ _ := by nlinarith

/-- The exponential is Lipschitz on bounded angles. -/
theorem old_exp_lip (hT : IsLieFrame M T) : ∃ C : ℝ, 1 ≤ C ∧ ∀ a b : OldV M, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
    M.chordDist (expG M T a) (expG M T b) ≤ C * ‖a - b‖ := by
  have hsm := old_mat_smooth (M := M) T
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : OldV M) 1).exists_bound_of_continuousOn
    ((hsm.continuous_fderiv (by norm_num)).continuousOn)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Metric.mem_closedBall_self zero_le_one))
  refine ⟨1 + M.repDim * B, le_add_of_nonneg_right (by positivity), fun a b ha hb => ?_⟩
  have h1 := (convex_closedBall (0 : OldV M) 1).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := oldMat T) (C := B)
    (fun y _ => hsm.contDiffAt.differentiableAt (by norm_num)) hB (mem_closedBall_zero_iff.mpr hb)
    (mem_closedBall_zero_iff.mpr ha)
  rw [old_mat_eq hT, old_mat_eq hT] at h1
  calc M.chordDist (expG M T a) (expG M T b) ≤ M.repDim * ‖M.ρ (expG M T a) - M.ρ (expG M T b)‖ := by
        rw [← fnorm_rho_sub]; exact old_fnorm_le_norm _
    _ ≤ M.repDim * (B * ‖a - b‖) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ ≤ _ := by nlinarith [norm_nonneg (a - b)]

end PCMMassGap
