-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvVertexForm30B
public import PCMMassGap.Proofs.SectionThreeGasEnvVertexBase30B
public import PCMMassGap.Proofs.SectionThreeOrbitProj30B
public import Mathlib.Analysis.Matrix.Normed
import Mathlib

/-!
# Section 3, the gas of one step: jets of matrices near the identity

* `envv_sq_diff`: a row against the square of its coordinates in the frame.
* `envv_comb_row`: a combination of matrices `exp ξ exp y` minus its tangent part is of second order.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ContDiff Topology
open Classical Filter

/-! ### 1. Linear maps on finite dimensional spaces -/

section Linear

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A linear map keeps the rate and changes the size by a constant. -/
lemma envv_lin_const [FiniteDimensional ℝ F] (A : F →ₗ[ℝ] G) : ∃ C : ℝ, 1 ≤ C ∧ ContDiff ℝ 8 (fun x => A x) ∧
    (∀ x, ‖A x‖ ≤ C * ‖x‖) ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → F} {x : E} {D s : ℝ}, 0 ≤ D → EnvJet f x D s →
      EnvJet (fun y => A (f y)) x D (C * s) := by
  let B : F →L[ℝ] G := LinearMap.toContinuousLinearMap A
  refine ⟨1 + ‖B‖, le_add_of_nonneg_right (norm_nonneg _), B.contDiff, fun x => ?_, fun hD hf => ?_⟩
  · exact (B.le_opNorm x).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · exact envv_jet_linear hD B (by linarith) hf

/-- A bilinear map. -/
lemma envv_bil_const [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] (B : F →ₗ[ℝ] G →ₗ[ℝ] H) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → F} {g : E → G} {x : E} {D s s' : ℝ}, 0 ≤ D →
      EnvJet f x D s → EnvJet g x D s' → EnvJet (fun y => B (f y) (g y)) x D (C * (s * s')) := by
  let B' : F →L[ℝ] G →L[ℝ] H :=
    LinearMap.toContinuousLinearMap ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := G) (F' := H)).toLinearMap ∘ₗ B)
  refine ⟨1 + ‖B'‖ * 256, le_add_of_nonneg_right (by positivity), fun {E} _ _ {f g x D s s'} hD hf hg => ?_⟩
  have h := envv_jet_bilin B' hD le_rfl hf hg
  refine envv_jet_mono hD le_rfl ?_ h
  exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (envv_jet_nonneg hf) (envv_jet_nonneg hg))

/-- The derivative vanishes if it vanishes along all lines. -/
lemma envv_fderiv_zero {g : F → G} (hg : DifferentiableAt ℝ g 0)
    (h : ∀ v : F, HasDerivAt (fun t : ℝ => g (t • v)) 0 0) : fderiv ℝ g 0 = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have h2 : HasFDerivAt g (fderiv ℝ g 0) ((0 : ℝ) • v) := by rw [zero_smul]; exact hg.hasFDerivAt
  exact (h2.comp_hasDerivAt (0 : ℝ) h1).unique (h v)

end Linear

lemma envv_eight_le : (8 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  have h : ((8 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  exact h

section Mat

open scoped Matrix.Norms.Operator

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-- The matrix algebra. -/
abbrev EMat (N : ℕ) : Type := Matrix (Fin N) (Fin N) ℂ

lemma real_smul_mat {N : ℕ} (c : ℝ) (A : EMat N) : (c : ℂ) • A = c • A := Complex.coe_smul c A

/-- The Frobenius product as a bilinear map. -/
noncomputable def frobB (N : ℕ) : EMat N →ₗ[ℝ] EMat N →ₗ[ℝ] ℝ where
  toFun A := Extract.pairL A
  map_add' A A' := by
    ext B
    change frobInner (A + A') B = frobInner A B + frobInner A' B
    rw [frobInner_comm_oc, frobInner_add_right_oc, frobInner_comm_oc B, frobInner_comm_oc B]
  map_smul' c A := by
    ext B
    change frobInner (c • A) B = c * frobInner A B
    rw [← real_smul_mat c A, frobInner_smul_left_oc]

/-- Element of the Lie algebra with given coordinates. -/
noncomputable def elieL (T : Fin M.dim → EMat M.repDim) : (Fin M.dim → ℝ) →ₗ[ℝ] EMat M.repDim where
  toFun := lieElt T
  map_add' x y := by
    unfold lieElt
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [Pi.add_apply, Complex.ofReal_add, add_smul]
  map_smul' c x := by
    unfold lieElt
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by ext i j; simp [mul_assoc]

/-- Coordinates in the frame. -/
noncomputable def ecoL (T : Fin M.dim → EMat M.repDim) : EMat M.repDim →ₗ[ℝ] (Fin M.dim → ℝ) where
  toFun A a := frobInner (T a) A
  map_add' A B := by funext a; exact frobInner_add_right_oc _ _ _
  map_smul' c A := by
    funext a
    change frobInner (T a) (c • A) = c * frobInner (T a) A
    rw [← real_smul_mat c A, frobInner_smul_right_oc]

lemma elieL_apply (y : Fin M.dim → ℝ) : elieL T y = lieElt T y := rfl

lemma ecoL_apply (A : EMat M.repDim) (a : Fin M.dim) : ecoL T A a = frobInner (T a) A := rfl

lemma ecoL_lie (hT : IsLieFrame M T) (y : Fin M.dim → ℝ) : ecoL T (elieL T y) = y :=
  funext fun a => frobInner_lieElt hT.orth a y

/-! ### 2. Squares -/

/-- The square of a row minus the square of its tangent coordinates `ℓ`. -/
theorem envv_sq_diff (hT : IsLieFrame M T) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → EMat M.repDim} {ℓ : E → Fin M.dim → ℝ} {x : E} {D s₁ s₂ : ℝ}, 0 ≤ D → s₂ ≤ s₁ →
      EnvJet (fun θ => A θ - lieElt T (ℓ θ)) x D s₂ → EnvJet ℓ x D s₁ →
      EnvJet (fun θ => frobNormSq (A θ) - ∑ a, ℓ θ a ^ 2) x D (C * (s₁ * s₂)) := by
  obtain ⟨Cf, hCf, hfrob⟩ := envv_bil_const (frobB M.repDim)
  obtain ⟨Ce, hCe, -, -, helie⟩ := envv_lin_const (elieL T)
  refine ⟨Cf * (1 + 2 * Ce), by nlinarith, ?_⟩
  intro E _ _ A ℓ x D s₁ s₂ hD hs hA hℓ
  have h1 : EnvJet (fun θ => lieElt T (ℓ θ)) x D (Ce * s₁) := helie hD hℓ
  have h2 := envv_jet_add (hfrob hD hA hA) (envv_jet_smul hD 2 (hfrob hD hA h1))
  have hs2 := envv_jet_nonneg hA
  have hs1 := envv_jet_nonneg hℓ
  refine envv_jet_congr (envv_jet_mono hD le_rfl ?_ h2) (Eventually.of_forall fun θ => ?_)
  · rw [abs_two]
    have h3 : s₂ * s₂ ≤ s₁ * s₂ := mul_le_mul_of_nonneg_right hs hs2
    have hCf0 : 0 ≤ Cf := by linarith
    calc Cf * (s₂ * s₂) + 2 * (Cf * (s₂ * (Ce * s₁))) ≤ Cf * (s₁ * s₂) + 2 * (Cf * (s₂ * (Ce * s₁))) := by gcongr
      _ = _ := by ring
  · simp only [smul_eq_mul]
    rw [← frobNormSq_lieElt hT.orth (ℓ θ)]
    set Λ := lieElt T (ℓ θ)
    change frobNormSq (A θ) - frobNormSq Λ = frobNormSq (A θ - Λ) + 2 * frobInner (A θ - Λ) Λ
    have h6 : frobInner (A θ - Λ) Λ = frobInner Λ (A θ) - frobNormSq Λ := by
      rw [frobInner_comm_oc, frobInner_sub_right_oc]; rfl
    rw [frobNormSq_sub_oc, h6]; ring

/-! ### 3. Factors near the identity -/

lemma expMat_contDiff8 : ContDiff ℝ 8 (expMat T) := (contDiff_expMat T).of_le envv_eight_le

/-- `exp ξ exp y - 1` minus its tangent part. -/
noncomputable def twoErr (T : Fin M.dim → EMat M.repDim) (p : (Fin M.dim → ℝ) × (Fin M.dim → ℝ)) : EMat M.repDim :=
  expMat T p.1 * expMat T p.2 - 1 - elieL T p.1 - elieL T (ecoL T (expMat T p.2 - 1))

lemma twoErr_zero : twoErr T 0 = 0 := by
  unfold twoErr
  rw [Prod.fst_zero, Prod.snd_zero, expMat_zero, one_mul, sub_self, map_zero, map_zero, map_zero, sub_zero, sub_zero]

lemma twoErr_smooth : ContDiff ℝ 8 (twoErr T) := by
  obtain ⟨-, -, h3, -, -⟩ := envv_lin_const (elieL T)
  obtain ⟨-, -, h4, -, -⟩ := envv_lin_const (ecoL T)
  have h1 : ContDiff ℝ 8 fun p : (Fin M.dim → ℝ) × (Fin M.dim → ℝ) => expMat T p.1 :=
    expMat_contDiff8.comp contDiff_fst
  have h2 : ContDiff ℝ 8 fun p : (Fin M.dim → ℝ) × (Fin M.dim → ℝ) => expMat T p.2 :=
    expMat_contDiff8.comp contDiff_snd
  exact (((h1.mul h2).sub contDiff_const).sub (h3.comp contDiff_fst)).sub (h3.comp (h4.comp (h2.sub contDiff_const)))

/-- The derivative of a linear image of a curve. -/
lemma envv_lin_deriv {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ F] (A : F →ₗ[ℝ] G) {f : ℝ → F} {f' : F} (h : HasDerivAt f f' 0) :
    HasDerivAt (fun t => A (f t)) (A f') 0 :=
  (LinearMap.toContinuousLinearMap A).hasFDerivAt.comp_hasDerivAt 0 h

lemma envv_line_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : F) :
    HasDerivAt (fun t : ℝ => t • v) v 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const v

lemma twoErr_fderiv (hT : IsLieFrame M T) : fderiv ℝ (twoErr T) 0 = 0 := by
  refine envv_fderiv_zero (twoErr_smooth.differentiable (by norm_num)).differentiableAt fun v => ?_
  have h1 := hasDerivAt_expMat T v.1
  have h2 := hasDerivAt_expMat T v.2
  have h3 := (((h1.mul h2).sub_const (1 : EMat M.repDim)).sub (envv_lin_deriv (elieL T) (envv_line_deriv v.1))).sub
    (envv_lin_deriv (elieL T) (envv_lin_deriv (ecoL T) (h2.sub_const (1 : EMat M.repDim))))
  have h4 : lieElt T v.1 * expMat T ((0 : ℝ) • v.2) + expMat T ((0 : ℝ) • v.1) * lieElt T v.2 - elieL T v.1 -
      elieL T (ecoL T (lieElt T v.2)) = 0 := by
    rw [zero_smul, zero_smul, expMat_zero, mul_one, one_mul, ← elieL_apply, ← elieL_apply, ecoL_lie hT]; abel
  rw [h4] at h3
  exact h3

/-- `exp ξ - 1 - ξ` in the Lie algebra. -/
noncomputable def oneErr (T : Fin M.dim → EMat M.repDim) (ξ : Fin M.dim → ℝ) : EMat M.repDim :=
  expMat T ξ - 1 - elieL T ξ

theorem envv_oneErr (T : Fin M.dim → EMat M.repDim) : ∃ r₁ C : ℝ, 0 < r₁ ∧ 1 ≤ C ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ξ : E → Fin M.dim → ℝ} {x : E} {D s : ℝ}, 0 ≤ D →
      0 < s → s ≤ r₁ → EnvJet ξ x D s → EnvJet (fun θ => oneErr T (ξ θ)) x D (C * s ^ 2) := by
  obtain ⟨-, -, h3, -, -⟩ := envv_lin_const (elieL T)
  have hs : ContDiff ℝ 8 (oneErr T) := (expMat_contDiff8.sub contDiff_const).sub h3
  refine envv_jet_small2 (g := oneErr T) hs.contDiffAt ?_ ?_
  · unfold oneErr; rw [expMat_zero, sub_self, map_zero, sub_zero]
  · refine envv_fderiv_zero (hs.differentiable (by norm_num)).differentiableAt fun v => ?_
    have h := ((hasDerivAt_expMat T v).sub_const (1 : EMat M.repDim)).sub
      (envv_lin_deriv (elieL T) (envv_line_deriv v))
    rw [← elieL_apply, sub_self] at h
    exact h

theorem envv_expErr (T : Fin M.dim → EMat M.repDim) : ∃ r₁ C : ℝ, 0 < r₁ ∧ 1 ≤ C ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ξ : E → Fin M.dim → ℝ} {x : E} {D s : ℝ}, 0 ≤ D →
      0 < s → s ≤ r₁ → EnvJet ξ x D s → EnvJet (fun θ => expMat T (ξ θ) - 1) x D (C * s) :=
  envv_jet_small1 (g := fun ξ => expMat T ξ - 1) (expMat_contDiff8.sub contDiff_const).contDiffAt
    (by simp only [expMat_zero, sub_self])

/-- Tangent coordinates of a combination of products `exp ξ exp y`: linear in `ξ`, exact in `y`. -/
noncomputable def combTan (T : Fin M.dim → EMat M.repDim) {ι : Type} [Fintype ι] (c : ι → ℝ)
    (ξ y : ι → Fin M.dim → ℝ) (a : Fin M.dim) : ℝ :=
  ∑ k, c k * (ξ k a + frobInner (T a) (expMat T (y k)))

lemma combTan_eq {ι : Type} [Fintype ι] (c : ι → ℝ) (ξ y : ι → Fin M.dim → ℝ) :
    combTan T c ξ y = ∑ k, c k • (ξ k + ecoL T (expMat T (y k))) := by
  funext a; rw [Finset.sum_apply]; rfl

/-- **A combination of products `exp ξ exp y` against its tangent part.** If the coefficients almost add up to zero,
the difference is of second order and the tangent part of first order. -/
theorem envv_comb_row (hT : IsLieFrame M T) : ∃ r₁ C : ℝ, 0 < r₁ ∧ 1 ≤ C ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type} [Fintype ι] (c : ι → ℝ)
      {ξ y : E → ι → Fin M.dim → ℝ} {x : E} {D s C₁ ε : ℝ}, 0 ≤ D → 0 < s → s ≤ r₁ → ∑ k, |c k| ≤ C₁ → |∑ k, c k| ≤ ε →
      (∀ k, c k ≠ 0 → EnvJet (fun θ => ξ θ k) x D s) → (∀ k, c k ≠ 0 → EnvJet (fun θ => y θ k) x D s) →
      EnvJet (fun θ => ∑ k, c k • (expMat T (ξ θ k) * expMat T (y θ k)) - lieElt T (combTan T c (ξ θ) (y θ))) x D
        (C * (C₁ * s ^ 2 + ε)) ∧
      EnvJet (fun θ => combTan T c (ξ θ) (y θ)) x D (C * (C₁ * s + ε)) := by
  obtain ⟨r₁, C₂, hr₁, hC₂, h2⟩ := envv_jet_small2 (g := twoErr T) twoErr_smooth.contDiffAt twoErr_zero (twoErr_fderiv hT)
  obtain ⟨r₂, C₃, hr₂, hC₃, h3⟩ := envv_expErr T
  obtain ⟨Cc, hCc, -, -, heco⟩ := envv_lin_const (ecoL T)
  let K₀ : EMat M.repDim := 1 - elieL T (ecoL T 1)
  let K₁ : Fin M.dim → ℝ := ecoL T 1
  have n0 := norm_nonneg K₀
  have n1 := norm_nonneg K₁
  have n2 : 0 ≤ Cc * C₃ := by positivity
  refine ⟨min r₁ r₂, C₂ + ‖K₀‖ + (1 + Cc * C₃) + ‖K₁‖, lt_min hr₁ hr₂, by linarith, ?_⟩
  intro E _ _ ι _ c ξ y x D s C₁ ε hD hs hsr hC₁ hε hξ hy
  have hC₁0 : 0 ≤ C₁ := (Finset.sum_nonneg fun k _ => abs_nonneg _).trans hC₁
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans hε
  have hc0 : EnvJet (fun _ : E => (∑ k, c k) • K₀) x D (ε * ‖K₀‖) := by
    refine envv_jet_const hD _ ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hε n0
  have hc1 : EnvJet (fun _ : E => (∑ k, c k) • K₁) x D (ε * ‖K₁‖) := by
    refine envv_jet_const hD _ ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hε n1
  constructor
  · have h4 : EnvJet (fun θ => ∑ k, c k • twoErr T (ξ θ k, y θ k)) x D (C₁ * (C₂ * s ^ 2)) :=
      envv_jet_comb c hD (by positivity) hC₁ fun k hk =>
        h2 hD hs (hsr.trans (min_le_left _ _)) (envv_jet_prodMk (hξ k hk) (hy k hk))
    refine envv_jet_congr (envv_jet_mono hD le_rfl ?_ (envv_jet_add h4 hc0)) (Eventually.of_forall fun θ => ?_)
    · have h5 : 0 ≤ C₁ * s ^ 2 := by positivity
      calc C₁ * (C₂ * s ^ 2) + ε * ‖K₀‖ = C₂ * (C₁ * s ^ 2) + ‖K₀‖ * ε := by ring
        _ ≤ (C₂ + ‖K₀‖ + (1 + Cc * C₃) + ‖K₁‖) * (C₁ * s ^ 2) + (C₂ + ‖K₀‖ + (1 + Cc * C₃) + ‖K₁‖) * ε :=
          add_le_add (mul_le_mul_of_nonneg_right (by linarith) h5) (mul_le_mul_of_nonneg_right (by linarith) hε0)
        _ = _ := by ring
    · have h6 : lieElt T (combTan T c (ξ θ) (y θ)) =
          ∑ k, c k • (elieL T (ξ θ k) + elieL T (ecoL T (expMat T (y θ k)))) := by
        rw [← elieL_apply, combTan_eq, map_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [map_smul, map_add]
      beta_reduce
      rw [h6, Finset.sum_smul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← smul_sub, ← smul_add]
      congr 1
      simp only [twoErr, K₀, map_sub]
      abel
  · have h4 : EnvJet (fun θ => ∑ k, c k • (ξ θ k + ecoL T (expMat T (y θ k) - 1))) x D (C₁ * (s + Cc * (C₃ * s))) :=
      envv_jet_comb c hD (by positivity) hC₁ fun k hk => envv_jet_add (hξ k hk)
        (heco hD (h3 hD hs (hsr.trans (min_le_right _ _)) (hy k hk)))
    refine envv_jet_congr (envv_jet_mono hD le_rfl ?_ (envv_jet_add h4 hc1)) (Eventually.of_forall fun θ => ?_)
    · have h5 : 0 ≤ C₁ * s := by positivity
      calc C₁ * (s + Cc * (C₃ * s)) + ε * ‖K₁‖ = (1 + Cc * C₃) * (C₁ * s) + ‖K₁‖ * ε := by ring
        _ ≤ (C₂ + ‖K₀‖ + (1 + Cc * C₃) + ‖K₁‖) * (C₁ * s) + (C₂ + ‖K₀‖ + (1 + Cc * C₃) + ‖K₁‖) * ε :=
          add_le_add (mul_le_mul_of_nonneg_right (by linarith) h5) (mul_le_mul_of_nonneg_right (by linarith) hε0)
        _ = _ := by ring
    · beta_reduce
      rw [combTan_eq, Finset.sum_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← smul_add, map_sub]
      congr 1
      simp only [K₁]
      abel

end Mat

end PCMMassGap
