-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumBall30B
public import PCMMassGap.Proofs.SectionThreeVacuumFrame30B
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib

/-!
# Section 3, the vacuum part: the logarithmic chart

* `exists_logChart`: near the identity the coordinates of the logarithm are a smooth function of the tangent
  coordinates of `ρ(u) - 1`.
* `chart_jet`: eight derivatives in the normalized angles give eight normalized derivatives in the spins.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ContDiff
open MeasureTheory Classical Filter
open Extract (path latNorm_nonneg lie lieL pairL sandwich dirL)

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-! ### 1. The chart -/

lemma vac_eq_zero_of_frobNormSq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (h : frobNormSq A = 0) : A = 0 := by
  rw [frobNormSq_eq_sum_normSq, Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _] at h
  ext j i
  have h1 := h i (Finset.mem_univ i)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _] at h1
  exact Complex.normSq_eq_zero.mp (h1 j (Finset.mem_univ j))

lemma continuous_chord_one (M : PCMGroupRep) : Continuous fun u : M.G => M.chordDist u 1 := by
  have h1 : Continuous fun u : M.G => (u, (1 : M.G)) := continuous_id.prodMk continuous_const
  exact Continuous.comp (g := fun p : M.G × M.G => M.chordDist p.1 p.2) (f := fun u : M.G => (u, (1 : M.G)))
    (Extract.continuous_chord M) h1

lemma chord_pos_of_ne {u : M.G} (hu : u ≠ 1) : 0 < M.chordDist u 1 := by
  refine lt_of_le_of_ne (Extract.chord_nonneg M _ _) fun h => hu ?_
  apply M.ρ_faithful
  have h3 := chordDist_sq_def M u 1
  rw [← h, zero_pow two_ne_zero] at h3
  exact sub_eq_zero.mp (vac_eq_zero_of_frobNormSq h3.symm)

/-- Neighborhoods of the identity contain a ball of the chord metric. -/
lemma exists_chord_ball (M : PCMGroupRep) {W : Set M.G} (hW : W ∈ nhds (1 : M.G)) :
    ∃ r : ℝ, 0 < r ∧ ∀ u : M.G, M.chordDist u 1 < r → u ∈ W := by
  obtain ⟨O, hOW, hO, h1⟩ := mem_nhds_iff.mp hW
  have hK : IsCompact Oᶜ := hO.isClosed_compl.isCompact
  by_cases hne : (Oᶜ).Nonempty
  · obtain ⟨u₀, hu₀, hmin⟩ := hK.exists_isMinOn hne (continuous_chord_one M).continuousOn
    have hne1 : u₀ ≠ 1 := fun h => hu₀ (h ▸ h1)
    refine ⟨M.chordDist u₀ 1, chord_pos_of_ne hne1, fun u hu => hOW ?_⟩
    by_contra h
    have h2 : M.chordDist u₀ 1 ≤ M.chordDist u 1 := isMinOn_iff.mp hmin u h
    exact absurd h2 (not_le.mpr hu)
  · refine ⟨1, one_pos, fun u _ => hOW ?_⟩
    by_contra hu
    exact hne ⟨u, hu⟩

/-- Tangent coordinates of `ρ(u) - 1`. -/
noncomputable def tanCoord (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (u : M.G) : Fin M.dim → ℝ :=
  fun a => frobInner (T a) (M.ρ u - 1)

lemma norm_tanCoord_le (hT : IsLieFrame M T) (u : M.G) : ‖tanCoord T u‖ ≤ M.chordDist u 1 := by
  refine (pi_norm_le_iff_of_nonneg (Extract.chord_nonneg M _ _)).mpr fun a => ?_
  have h4 := abs_frobInner_le_sqrt_mul (T a) (M.ρ u - 1)
  have h5 : frobNormSq (T a) = 1 := by unfold frobNormSq; rw [hT.orth, ite_eq_left rfl]
  rw [h5, Real.sqrt_one, one_mul] at h4
  rw [Real.norm_eq_abs]
  refine h4.trans (le_of_eq ?_)
  unfold PCMGroupRep.chordDist
  rw [map_one]

section Smooth

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The exponential in tangent coordinates. -/
noncomputable def expCoord (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (y : Fin M.dim → ℝ) :
    Fin M.dim → ℝ := fun a => frobInner (T a) (NormedSpace.exp (lie T y) - 1)

lemma tanCoord_expG (hT : IsLieFrame M T) (y : Fin M.dim → ℝ) : tanCoord T (expG M T y) = expCoord T y := by
  unfold tanCoord expCoord
  rw [hT.rho_expG]
  rfl

lemma contDiff_expCoord (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : ContDiff ℝ ω (expCoord T) := by
  refine contDiff_pi.mpr fun a => ?_
  exact (LinearMap.toContinuousLinearMap (pairL (T a))).contDiff.comp
    ((Extract.contDiff_expMat.comp (lieL T).contDiff).sub contDiff_const)

lemma hasFDerivAt_expCoord (hT : IsLieFrame M T) :
    HasFDerivAt (expCoord T) ((ContinuousLinearEquiv.refl ℝ (Fin M.dim → ℝ) :
      (Fin M.dim → ℝ) ≃L[ℝ] (Fin M.dim → ℝ)) : (Fin M.dim → ℝ) →L[ℝ] (Fin M.dim → ℝ)) 0 := by
  refine hasFDerivAt_pi'' fun a => ?_
  have h1 : HasFDerivAt (fun X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => NormedSpace.exp X)
      (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ →L[ℝ] Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (lieL T 0) := by
    rw [map_zero]; exact hasFDerivAt_exp_zero
  have h2 := (h1.comp (0 : Fin M.dim → ℝ) (lieL T).hasFDerivAt).sub_const 1
  have h3 := (LinearMap.toContinuousLinearMap (pairL (T a))).hasFDerivAt.comp (0 : Fin M.dim → ℝ) h2
  refine h3.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun y => ?_
  change frobInner (T a) (lie T y) = y a
  exact Extract.coord_lie hT y a

/-- **The logarithm in tangent coordinates.** -/
theorem exists_logChart (hT : IsLieFrame M T) : ∃ (Lg : (Fin M.dim → ℝ) → Fin M.dim → ℝ) (r₁ C₁ : ℝ),
    0 < r₁ ∧ 1 ≤ C₁ ∧ ContDiffOn ℝ 8 Lg (Metric.ball 0 r₁) ∧
    (∀ w ∈ Metric.ball (0 : Fin M.dim → ℝ) r₁, ∀ i : ℕ, i ≤ 8 → ‖iteratedFDeriv ℝ i Lg w‖ ≤ C₁) ∧
    (∀ w ∈ Metric.ball (0 : Fin M.dim → ℝ) r₁, ‖Lg w‖ ≤ C₁ * ‖w‖) ∧
    ∀ u : M.G, M.chordDist u 1 < r₁ → tanCoord T u ∈ Metric.ball (0 : Fin M.dim → ℝ) r₁ ∧
      expG M T (Lg (tanCoord T u)) = u := by
  have hc : ContDiffAt ℝ 8 (expCoord T) 0 := ((contDiff_expCoord T).of_le le_top).contDiffAt
  have hd := hasFDerivAt_expCoord hT
  have hn : (8 : WithTop ℕ∞) ≠ 0 := by norm_num
  have h0 : expCoord T 0 = 0 := by
    rw [← tanCoord_expG hT, expG_zero]
    funext a
    simp only [tanCoord, map_one, sub_self]
    exact (pairL (T a)).map_zero
  let Φ := hc.toOpenPartialHomeomorph (expCoord T) hd hn
  let Lg := hc.localInverse hd hn
  have hLg : ContDiffAt ℝ 8 Lg 0 := h0 ▸ hc.to_localInverse hd hn
  have hLg0 : Lg 0 = 0 := by
    have h1 := hc.localInverse_apply_image hd hn
    rwa [h0] at h1
  have hsrc : Φ.source ∈ nhds (0 : Fin M.dim → ℝ) :=
    Φ.open_source.mem_nhds (hc.mem_toOpenPartialHomeomorph_source hd hn)
  have hinv : ∀ y ∈ Φ.source, Lg (expCoord T y) = y := fun y hy => Φ.left_inv hy
  -- a ball with bounded derivatives
  obtain ⟨u, huo, h0u, hu⟩ := exists_isOpen_contDiffOn hLg
  obtain ⟨r₂, hr₂, hball⟩ := Metric.isOpen_iff.mp huo 0 h0u
  have hsub : Metric.closedBall (0 : Fin M.dim → ℝ) (r₂ / 2) ⊆ u :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hbd : ∀ i ∈ Finset.range 9, ∃ K : ℝ, 0 ≤ K ∧ ∀ w ∈ Metric.closedBall (0 : Fin M.dim → ℝ) (r₂ / 2),
      ‖iteratedFDeriv ℝ i Lg w‖ ≤ K := by
    intro i hi
    have hi' : ((i : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast (Finset.mem_range_succ_iff.mp hi)
    have h2 : ContinuousOn (iteratedFDeriv ℝ i Lg) u :=
      (hu.continuousOn_iteratedFDerivWithin hi' huo.uniqueDiffOn).congr fun w hw =>
        (iteratedFDerivWithin_of_isOpen i huo hw).symm
    obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Fin M.dim → ℝ) (r₂ / 2)).exists_bound_of_continuousOn
      (h2.mono hsub)
    exact ⟨max K 0, le_max_right _ _, fun w hw => (hK w hw).trans (le_max_left _ _)⟩
  choose! K hK0 hK using hbd
  set C₁ := 1 + ∑ i ∈ Finset.range 9, K i with hC₁
  have hKC : ∀ i ∈ Finset.range 9, K i ≤ C₁ := fun i hi => by
    have := Finset.single_le_sum hK0 hi
    linarith
  -- a neighborhood of the identity in the group
  obtain ⟨r₀, hr₀, W₀, hW₀, h1W, ψ, expMap, c₀, hc₀, -, hψc, hexpc, hψ1, -, hρ, -, -, hleft, -⟩ :=
    exists_local_exp_haar_chart M T hT.skew hT.orth hT.exp_mem hT.mem_span hT.closed
  have hE : expMap = expG M T := by
    funext y; apply M.ρ_faithful; rw [hρ, hT.rho_expG]
  subst hE
  have hW : W₀ ∩ ψ ⁻¹' Φ.source ∈ nhds (1 : M.G) := by
    refine inter_mem (hW₀.mem_nhds h1W) ?_
    exact (hψc.continuousAt (hW₀.mem_nhds h1W)).preimage_mem_nhds (by rw [hψ1]; exact hsrc)
  obtain ⟨r₃, hr₃, h3⟩ := exists_chord_ball M hW
  have hcoord : ∀ u : M.G, ‖tanCoord T u‖ ≤ M.chordDist u 1 := norm_tanCoord_le hT
  refine ⟨Lg, min (r₂ / 2) r₃, C₁, lt_min (by linarith) hr₃, ?_, hu.mono ?_, fun w hw i hi => ?_, fun w hw => ?_,
    fun v hv => ⟨?_, ?_⟩⟩
  · have := Finset.sum_nonneg hK0; linarith
  · exact (Metric.ball_subset_ball (min_le_left _ _)).trans (Metric.ball_subset_closedBall.trans hsub)
  · exact (hK i (Finset.mem_range.mpr (by omega)) w (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (min_le_left _ _) hw))).trans (hKC i (Finset.mem_range.mpr (by omega)))
  · have hcv := (convex_closedBall (0 : Fin M.dim → ℝ) (r₂ / 2)).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := Lg) (C := C₁) (fun x hx => (hu.contDiffAt (huo.mem_nhds (hsub hx))).differentiableAt
        (by norm_num)) (fun x hx => by
          rw [← norm_iteratedFDeriv_one]
          exact (hK 1 (by simp) x hx).trans (hKC 1 (by simp)))
      (Metric.mem_closedBall_self (by linarith)) (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (min_le_left _ _) hw))
    rwa [hLg0, sub_zero, sub_zero] at hcv
  · rw [mem_ball_zero_iff]
    exact (hcoord v).trans_lt hv
  · obtain ⟨h5, h6⟩ := h3 v (hv.trans_le (min_le_right _ _))
    have h7 : expG M T (ψ v) = v := hleft v h5
    have h8 : tanCoord T v = expCoord T (ψ v) := by rw [← tanCoord_expG hT, h7]
    rw [h8, hinv _ h6, h7]

end Smooth

/-! ### 2. Composition at a point -/

section Comp

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The derivatives of a composition, at one point. -/
lemma norm_iteratedFDeriv_comp_at {g : F → G} {f : E → F} {x : E} {n : ℕ} (hn : n ≤ 8)
    (hg : ContDiffAt ℝ 8 g (f x)) (hf : ContDiffAt ℝ 8 f x) {C D : ℝ}
    (hC : ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n.factorial * C * D ^ n := by
  obtain ⟨t, hto, hxt, hgt⟩ := exists_isOpen_contDiffOn hg
  obtain ⟨s, hso, hxs, hfs⟩ := exists_isOpen_contDiffOn hf
  have hopen : IsOpen (s ∩ f ⁻¹' t) := hfs.continuousOn.isOpen_inter_preimage hso hto
  have hx : x ∈ s ∩ f ⁻¹' t := ⟨hxs, hxt⟩
  have h := norm_iteratedFDerivWithin_comp_le hgt (hfs.mono Set.inter_subset_left)
    (by exact_mod_cast hn : (n : WithTop ℕ∞) ≤ 8) hto.uniqueDiffOn hopen.uniqueDiffOn (fun y hy => hy.2) hx
    (C := C) (D := D)
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i hto hxt]; exact hC i hi)
    (fun i h1 hi => by rw [iteratedFDerivWithin_of_isOpen i hopen hx]; exact hD i h1 hi)
  rwa [iteratedFDerivWithin_of_isOpen n hopen hx] at h

/-- The derivatives of a function with values in a finite product. -/
lemma norm_iteratedFDeriv_pi_le {ι : Type*} [Fintype ι] {f : E → ι → F} {x : E} (hf : ContDiffAt ℝ 8 f x)
    {i : ℕ} (hi : i ≤ 8) {K : ℝ} (hK : 0 ≤ K) (h : ∀ j, ‖iteratedFDeriv ℝ i (fun y => f y j) x‖ ≤ K) :
    ‖iteratedFDeriv ℝ i f x‖ ≤ K := by
  have hi' : ((i : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hi
  refine ContinuousMultilinearMap.opNorm_le_bound hK fun m => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => F) j).iteratedFDeriv_comp_left hf hi'
  have h2 : iteratedFDeriv ℝ i (fun y => f y j) x m = iteratedFDeriv ℝ i f x m j := by
    have h3 := congrArg (fun L => L m) h1
    exact h3
  rw [← h2]
  exact ((iteratedFDeriv ℝ i (fun y => f y j) x).le_opNorm m).trans
    (mul_le_mul_of_nonneg_right (h j) (by positivity))

/-- Precomposition with a linear map. -/
lemma norm_iteratedFDeriv_linear_le {g : F → G} (J : E →L[ℝ] F) {x : E} (hg : ContDiffAt ℝ 8 g (J x)) {i : ℕ}
    (hi : i ≤ 8) : ‖iteratedFDeriv ℝ i (g ∘ J) x‖ ≤ ‖iteratedFDeriv ℝ i g (J x)‖ * ‖J‖ ^ i := by
  rw [iteratedFDeriv_comp_linear_at J hg hi]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Comp

/-! ### 3. The tangent coordinates of moved spins -/

/-- Tangent coordinates of the ratio of two moved spins, as a function of the parameters. -/
noncomputable def relVec (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (x : LatticeSite) {r : ℕ}
    (v : Fin r → LatticeSite → Fin M.dim → ℝ) (q : LatticeSite → M.G) (θ : Fin r → ℝ) : Fin M.dim → ℝ :=
  tanCoord T (moveCfg M T v θ q x * (moveCfg M T v θ q (0, 0))⁻¹)

/-- The vector of the sandwiches with a fixed matrix. -/
noncomputable def sandVec (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (U : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (p : Extract.Two M) : Fin M.dim → ℝ :=
  fun a => sandwich T (T a) U p

lemma contDiff_sandVec (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (U : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : ContDiff ℝ 8 (sandVec (M := M) T U) :=
  contDiff_pi.mpr fun a => (Extract.contDiff_sandwich T (T a) U).of_le le_top

lemma sandVec_sum (U : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    sandVec (M := M) T U = fun p => ∑ k, Extract.coordMat U k • sandVec T (Extract.unitMat _ k) p := by
  funext p a
  rw [Finset.sum_apply]
  exact Extract.sandwich_sum (T a) U p

lemma relVec_eq (hT : IsLieFrame M T) (x : LatticeSite) {r : ℕ} (v : Fin r → LatticeSite → Fin M.dim → ℝ)
    (q : LatticeSite → M.G) : relVec T x v q = fun θ =>
      sandVec T (M.ρ (q x * (q (0, 0))⁻¹)) (dirL (fun i => v i x) (fun i => v i (0, 0)) θ) -
        fun a => frobInner (T a) 1 := by
  funext θ a
  have h1 := Extract.rel_move hT (T a) x v q θ
  rw [Pi.sub_apply]
  refine Eq.trans ?_ h1
  unfold relVec tanCoord Extract.rel
  rw [Extract.rho_rel]

lemma norm_dirL_le {r : ℕ} (v w : Fin r → Fin M.dim → ℝ) {S : ℝ} (hS : 0 ≤ S) (hv : ∀ i a, |v i a| ≤ S)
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

/-- The tangent coordinates of the ratio have derivatives of the size of the directions. -/
theorem exists_relVec_bound (hT : IsLieFrame M T) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (r : ℕ) (v : Fin r → LatticeSite → Fin M.dim → ℝ) (q : LatticeSite → M.G) (x : LatticeSite) (S : ℝ),
      0 ≤ S → (∀ i a, |v i x a| ≤ S) → (∀ i a, |v i (0, 0) a| ≤ S) →
      ContDiff ℝ 8 (relVec T x v q) ∧ ∀ i : ℕ, 1 ≤ i → i ≤ 8 →
        ‖iteratedFDeriv ℝ i (relVec T x v q) 0‖ ≤ (C * (r * S)) ^ i := by
  let D : ℕ → ℝ := fun i => ∑ k, ‖iteratedFDeriv ℝ i (sandVec (M := M) T (Extract.unitMat _ k)) 0‖
  have hD : ∀ i, 0 ≤ D i := fun i => Finset.sum_nonneg fun k _ => norm_nonneg _
  refine ⟨1 + ∑ i ∈ Finset.range 9, D i, le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hD i),
    fun r v q x S hS hv hw => ?_⟩
  set C := 1 + ∑ i ∈ Finset.range 9, D i with hC
  have hC1 : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hD i)
  set U := M.ρ (q x * (q (0, 0))⁻¹) with hU
  set J := dirL (M := M) (fun i => v i x) (fun i => v i (0, 0)) with hJ
  have hW : ContDiff ℝ 8 fun p => sandVec (M := M) T U p - fun a => frobInner (T a) 1 :=
    (contDiff_sandVec T U).sub contDiff_const
  have heq : relVec T x v q = (fun p => sandVec (M := M) T U p - fun a => frobInner (T a) 1) ∘ J :=
    relVec_eq hT x v q
  rw [heq]
  refine ⟨hW.comp J.contDiff, fun i hi1 hi => ?_⟩
  have hi' : ((i : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hi
  have hDi : ‖iteratedFDeriv ℝ i (fun p => sandVec (M := M) T U p - fun a => frobInner (T a) 1) 0‖ ≤ D i := by
    have h1 : iteratedFDeriv ℝ i (fun p => sandVec (M := M) T U p - fun a => frobInner (T a) 1) 0 =
        iteratedFDeriv ℝ i (sandVec (M := M) T U) 0 := by
      have h2 := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := i) (x := (0 : Extract.Two M)) (f := sandVec (M := M) T U)
        (g := fun _ => -fun a => frobInner (T a) 1) ((contDiff_sandVec T U).contDiffAt.of_le hi') contDiffAt_const
      rw [iteratedFDeriv_const_of_ne (by omega)] at h2
      simp only [Pi.zero_apply, add_zero] at h2
      rw [← h2]
      congr 1
    rw [h1, sandVec_sum U, iteratedFDeriv_fun_sum_apply fun k _ =>
      (((contDiff_sandVec T (Extract.unitMat _ k)).const_smul (Extract.coordMat U k)).contDiffAt.of_le hi')]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have h3 := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := i) (a := Extract.coordMat U k)
      (x := (0 : Extract.Two M)) ((contDiff_sandVec T (Extract.unitMat _ k)).contDiffAt.of_le hi')
    change ‖iteratedFDeriv ℝ i (Extract.coordMat U k • sandVec (M := M) T (Extract.unitMat _ k)) 0‖ ≤ _
    rw [h3, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Extract.abs_coordMat_le _ k)
  have h4 := norm_iteratedFDeriv_linear_le J (x := 0) (hW.contDiffAt) hi
  rw [map_zero] at h4
  have hJn : ‖J‖ ≤ r * S := norm_dirL_le _ _ hS (fun i a => hv i a) (fun i a => hw i a)
  have hDC : D i ≤ C := by
    have := Finset.single_le_sum (fun i _ => hD i) (Finset.mem_range.mpr (by omega : i < 9))
    linarith
  refine h4.trans ?_
  calc _ ≤ C * (r * S) ^ i := mul_le_mul (hDi.trans hDC) (pow_le_pow_left₀ (norm_nonneg _) hJn i)
        (by positivity) (by linarith)
    _ ≤ C ^ i * (r * S) ^ i := mul_le_mul_of_nonneg_right (le_self_pow₀ hC1 (by omega)) (by positivity)
    _ = _ := (mul_pow _ _ _).symm

end PCMMassGap
