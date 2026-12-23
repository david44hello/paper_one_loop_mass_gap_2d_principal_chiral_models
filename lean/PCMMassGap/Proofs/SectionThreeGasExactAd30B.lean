-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeExtractFrame30B
public import PCMMassGap.Proofs.SectionThreeGasExactPhi30B
import Mathlib

/-!
# Section 3, the gas of one step: the adjoint action and the law of the field

* `exa_ad`: the adjoint action on coordinates as a linear map.
* `exa_det_ad`: the Haar density of the exponential chart is a class function.
* `exa_proj_two`: the nearest-point projection commutes with left and right multiplications inside the tube.
* `exa_gauss_ad`: a Gaussian law with independent colors is invariant under the adjoint action.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical Filter Extract

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-! ### 1. The adjoint action -/

/-- The adjoint action on coordinates as a linear map. -/
noncomputable def exa_ad (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (g : M.G) :
    (Fin M.dim → ℝ) →ₗ[ℝ] (Fin M.dim → ℝ) where
  toFun y := adVec T g y
  map_add' x y := by
    funext a
    simp only [adVec, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext a
    simp only [adVec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring

lemma exa_ad_apply (g : M.G) (y : Fin M.dim → ℝ) (a : Fin M.dim) :
    exa_ad T g y a = ∑ b, adCoord M T g a b * y b := rfl

lemma exa_ad_dot (hT : IsLieFrame M T) (g : M.G) (y z : Fin M.dim → ℝ) :
    ∑ a, exa_ad T g y a * exa_ad T g z a = ∑ a, y a * z a := adVec_dot hT g y z

lemma exa_ad_sq (hT : IsLieFrame M T) (g : M.G) (y : Fin M.dim → ℝ) :
    ∑ a, exa_ad T g y a ^ 2 = ∑ a, y a ^ 2 := by
  simpa only [sq] using exa_ad_dot hT g y y

lemma exa_ad_exp (hT : IsLieFrame M T) (g : M.G) (y : Fin M.dim → ℝ) :
    expG M T (exa_ad T g y) = g * expG M T y * g⁻¹ := expG_adVec hT g y

/-- Tangent coordinates of a conjugated matrix. -/
lemma exa_ad_coord (hT : IsLieFrame M T) (g : M.G) (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    (fun a => frobInner (T a) (M.ρ g * B * (M.ρ g)ᴴ)) = exa_ad T g fun a => frobInner (T a) B := by
  funext a
  have h2 : (M.ρ g)ᴴ * T a * M.ρ g ∈ Submodule.span ℝ (Set.range T) := by
    have h := ad_mem_span hT g⁻¹ (Submodule.subset_span (Set.mem_range_self a))
    rwa [← rho_star, Matrix.conjTranspose_conjTranspose] at h
  rw [frobInner_conj, ← lie_coord hT h2, frobInner_symm', frobInner_lie, exa_ad_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [adCoord_eq, frobInner_conj, frobInner_symm' (T b)]
  congr 1
  exact frobInner_symm' _ _

/-- The matrix of the adjoint action is orthogonal. -/
lemma exa_ad_orth (hT : IsLieFrame M T) (g : M.G) :
    (Matrix.of fun a b => adCoord M T g a b)ᵀ * (Matrix.of fun a b => adCoord M T g a b) = 1 := by
  ext b c
  rw [Matrix.mul_apply]
  have h1 := exa_ad_dot hT g (Pi.single b 1) (Pi.single c 1)
  have h2 : ∀ (d a : Fin M.dim), exa_ad T g (Pi.single d 1) a = adCoord M T g a d := fun d a => by
    rw [exa_ad_apply]; simp [Pi.single_apply]
  simp only [h2] at h1
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [h1, Matrix.one_apply]
  simp [Pi.single_apply, eq_comm]

lemma exa_dexp_conj {d : ℕ} (A Y : Matrix (Fin d) (Fin d) ℝ) (h1 : Aᵀ * A = 1) (h2 : A * Aᵀ = 1) :
    dexpSeries d (A * Y * Aᵀ) 1 = A * dexpSeries d Y 1 * Aᵀ := by
  have hpow : ∀ k : ℕ, (A * Y * Aᵀ) ^ k = A * Y ^ k * Aᵀ := fun k => by
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, h2]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc _ = A * Y ^ k * (Aᵀ * A) * Y * Aᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  unfold dexpSeries
  let _ := Matrix.linftyOpNormedRing (n := Fin d) (α := ℝ)
  let _ := Matrix.linftyOpNormedAlgebra (n := Fin d) (R := ℝ) (α := ℝ)
  have : CompleteSpace (Matrix (Fin d) (Fin d) ℝ) := FiniteDimensional.complete ℝ _
  have hs : Summable fun k : ℕ => ((-(1 : ℝ)) ^ k / ((k + 1).factorial : ℝ)) • Y ^ k := by
    refine Summable.of_norm_bounded_eventually_nat (Real.summable_pow_div_factorial ‖Y‖) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
    have hf : (1 : ℝ) / ((k + 1).factorial : ℝ) ≤ 1 / (k.factorial : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast k.factorial_pos)
        (by exact_mod_cast Nat.factorial_le (Nat.le_succ k))
    calc _ ≤ 1 / (k.factorial : ℝ) * ‖Y‖ ^ k :=
          mul_le_mul hf (norm_pow_le' Y hk) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  simp only [hpow]
  rw [← hs.tsum_mul_left, ← (hs.mul_left A).tsum_mul_right]
  exact tsum_congr fun k => by rw [Matrix.mul_smul, Matrix.smul_mul]

/-- **The Haar density is a class function.** -/
lemma exa_det_ad (hT : IsLieFrame M T) (g : M.G) (x : Fin M.dim → ℝ) :
    (dexpBasisMat T (∑ a, (exa_ad T g x a : ℂ) • T a) 1).det = (dexpBasisMat T (∑ a, (x a : ℂ) • T a) 1).det := by
  set A : Matrix (Fin M.dim) (Fin M.dim) ℝ := Matrix.of fun a b => adCoord M T g a b with hA
  have hA1 : Aᵀ * A = 1 := exa_ad_orth hT g
  have hA2 : A * Aᵀ = 1 := mul_eq_one_comm.mp hA1
  have hU : (M.ρ g)ᴴ * M.ρ g = 1 := M.ρ_unitary g
  have hU' : M.ρ g * (M.ρ g)ᴴ = 1 := rho_mul_conjTranspose M g
  set X := lie T x with hX
  have hXg : (∑ a, (exa_ad T g x a : ℂ) • T a) = M.ρ g * X * (M.ρ g)ᴴ := lie_adVec hT g x
  have hbas : ∀ B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ, ∀ a, frobInner (T a) (M.ρ g * B * (M.ρ g)ᴴ) =
      ∑ b, adCoord M T g a b * frobInner (T b) B := fun B a => congrFun (exa_ad_coord hT g B) a
  have hconj : adBasisMat T (M.ρ g * X * (M.ρ g)ᴴ) = A * adBasisMat T X * Aᵀ := by
    ext a c
    set S := lie T (fun b => adCoord M T g c b) with hS
    have h1 : T c = M.ρ g * S * (M.ρ g)ᴴ := by
      have h2 := lie_coord hT (ad_mem_span hT g⁻¹ (Submodule.subset_span (Set.mem_range_self c)))
      have h3 : S = M.ρ g⁻¹ * T c * (M.ρ g⁻¹)ᴴ := by
        rw [hS, ← h2]
        congr 1
        funext b
        exact (adCoord_inv g b c).symm
      rw [h3, ← rho_star, Matrix.conjTranspose_conjTranspose]
      calc T c = (M.ρ g * (M.ρ g)ᴴ) * T c * (M.ρ g * (M.ρ g)ᴴ) := by rw [hU', Matrix.one_mul, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    have h5 : matAd (M.ρ g * X * (M.ρ g)ᴴ) (T c) = M.ρ g * matAd X S * (M.ρ g)ᴴ := by
      rw [h1]
      unfold matAd
      have e : ∀ P Q : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
          M.ρ g * P * (M.ρ g)ᴴ * (M.ρ g * Q * (M.ρ g)ᴴ) = M.ρ g * (P * Q) * (M.ρ g)ᴴ := fun P Q => by
        calc _ = M.ρ g * P * ((M.ρ g)ᴴ * M.ρ g) * Q * (M.ρ g)ᴴ := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [e, e, Matrix.mul_sub, Matrix.sub_mul]
    change frobInner (T a) (matAd (M.ρ g * X * (M.ρ g)ᴴ) (T c)) = _
    rw [h5, hbas]
    have h6 : ∀ b, frobInner (T b) (matAd X S) = ∑ d, adCoord M T g c d * adBasisMat T X b d := fun b => by
      have h7 : matAd X S = ∑ d, adCoord M T g c d • matAd X (T d) := by
        rw [hS, lie_eq]; unfold matAd
        rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun d _ => by rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      rw [h7, frobInner_sum_right']
      exact Finset.sum_congr rfl fun d _ => by rw [frobInner_smul_right']; rfl
    rw [Matrix.mul_apply]
    simp only [h6, Matrix.mul_apply, Matrix.transpose_apply, hA, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hXg]
  unfold dexpBasisMat
  rw [hconj, exa_dexp_conj A _ hA1 hA2, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hA2,
    Matrix.det_one, one_mul]
  rfl

/-! ### 2. Left and right multiplication -/

/-- All spins multiplied by fixed elements. -/
def exa_two {S : Type*} (g h : M.G) (V : S → M.G) : S → M.G := fun x => g * V x * h

lemma exa_rho_two {S : Type*} (g h : M.G) (W : S → M.G) (x : S) :
    M.ρ (exa_two g h W x) = M.ρ g * M.ρ (W x) * M.ρ h := by
  unfold exa_two; rw [map_mul, map_mul]

lemma exa_chord_two (g h u v : M.G) : M.chordDist (g * u * h) (g * v * h) = M.chordDist u v := by
  rw [chordDist_mul_right, chordDist_mul_left]

lemma exa_inner_two {N : ℕ} (U W A B : Matrix (Fin N) (Fin N) ℂ) (hU : Uᴴ * U = 1) (hW : W * Wᴴ = 1) :
    frobInner (U * A * W) (U * B * W) = frobInner A B := by
  unfold frobInner
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  have h1 : Wᴴ * (Aᴴ * Uᴴ) * (U * B * W) = Wᴴ * (Aᴴ * B * W) := by
    calc _ = Wᴴ * (Aᴴ * (Uᴴ * U) * B * W) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one]
  rw [h1, Matrix.trace_mul_comm, Matrix.mul_assoc, hW, Matrix.mul_one]

lemma exa_norm_two {N : ℕ} (U W A : Matrix (Fin N) (Fin N) ℂ) (hU : Uᴴ * U = 1) (hW : W * Wᴴ = 1) :
    frobNormSq (U * A * W) = frobNormSq A := exa_inner_two U W A A hU hW

lemma exa_sum_two {κ : Type*} {N : ℕ} (s : Finset κ) (c : κ → ℂ) (A : κ → Matrix (Fin N) (Fin N) ℂ)
    (U W : Matrix (Fin N) (Fin N) ℂ) : ∑ k ∈ s, c k • (U * A k * W) = U * (∑ k ∈ s, c k • A k) * W := by
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_smul, Matrix.smul_mul]

lemma exa_smul_two {N : ℕ} (c : ℂ) (A U W : Matrix (Fin N) (Fin N) ℂ) : c • (U * A * W) = U * (c • A) * W := by
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- The projection commutes with multiplications inside the tube. -/
lemma exa_proj_two {L : ℕ} (spec : GroupObsSpec M L) (g h : M.G) {A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hA : ∃ k : M.G, frobNormSq (A - M.ρ k) < spec.δ ^ 2) :
    spec.proj (M.ρ g * A * M.ρ h) = g * spec.proj A * h := by
  have hU := M.ρ_unitary g
  have hV : M.ρ h * (M.ρ h)ᴴ = 1 := rho_mul_conjTranspose M h
  have hdist : ∀ k : M.G, frobNormSq (M.ρ g * A * M.ρ h - M.ρ (g * k * h)) = frobNormSq (A - M.ρ k) := fun k => by
    rw [map_mul, map_mul, ← sub_mul, ← mul_sub]
    exact exa_norm_two _ _ _ hU hV
  have hback : ∀ k : M.G, k = g * (g⁻¹ * k * h⁻¹) * h := fun k => by group
  have hA' : ∃ k : M.G, frobNormSq (M.ρ g * A * M.ρ h - M.ρ k) < spec.δ ^ 2 := by
    obtain ⟨k, hk⟩ := hA
    exact ⟨g * k * h, by rwa [hdist]⟩
  refine spec.proj_unique _ hA' _ _ (spec.proj_nearest _ hA') fun k => ?_
  rw [hdist, hback k, hdist]
  exact spec.proj_nearest _ hA _

lemma exa_tube_two {L : ℕ} (spec : GroupObsSpec M L) (g h : M.G) {A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} :
    (∃ k : M.G, frobNormSq (M.ρ g * A * M.ρ h - M.ρ k) < spec.δ ^ 2) ↔
      ∃ k : M.G, frobNormSq (A - M.ρ k) < spec.δ ^ 2 := by
  have hU := M.ρ_unitary g
  have hV : M.ρ h * (M.ρ h)ᴴ = 1 := rho_mul_conjTranspose M h
  have hdist : ∀ k : M.G, frobNormSq (M.ρ g * A * M.ρ h - M.ρ (g * k * h)) = frobNormSq (A - M.ρ k) := fun k => by
    rw [map_mul, map_mul, ← sub_mul, ← mul_sub]
    exact exa_norm_two _ _ _ hU hV
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨g⁻¹ * k * h⁻¹, ?_⟩
    rw [← hdist]
    have hback : g * (g⁻¹ * k * h⁻¹) * h = k := by group
    rwa [hback]
  · rintro ⟨k, hk⟩
    exact ⟨g * k * h, by rwa [hdist]⟩

/-- The square norm is convex. -/
lemma exa_norm_mean_le {κ : Type*} {N : ℕ} (s : Finset κ) (w : κ → ℝ) (hw : ∀ k ∈ s, 0 ≤ w k) (h1 : ∑ k ∈ s, w k = 1)
    (A : κ → Matrix (Fin N) (Fin N) ℂ) {ε : ℝ} (hA : ∀ k ∈ s, frobNormSq (A k) ≤ ε) :
    frobNormSq (∑ k ∈ s, (w k : ℂ) • A k) ≤ ε := by
  set S := ∑ k ∈ s, (w k : ℂ) • A k with hS
  have h0 : ∀ B : Matrix (Fin N) (Fin N) ℂ, 0 ≤ frobNormSq B := frobNormSq_nonneg_def
  have hc : ∀ (c : ℝ) (X : Matrix (Fin N) (Fin N) ℂ), ((c : ℂ) • X) = c • X := fun c X => Complex.coe_smul c X
  have h3 : ∑ k ∈ s, w k * frobInner S (A k) = frobNormSq S := by
    change _ = frobInner S S
    conv_rhs => rw [hS]
    rw [frobInner_sum_right']
    exact Finset.sum_congr rfl fun k _ => by rw [hc, frobInner_smul_right']
  have hsub : ∀ B C : Matrix (Fin N) (Fin N) ℂ, frobNormSq (B - C) = frobNormSq B - 2 * frobInner C B + frobNormSq C := by
    intro B C
    have e : B - C = B + (-1 : ℝ) • C := by rw [neg_one_smul, sub_eq_add_neg]
    change frobInner (B - C) (B - C) = frobInner B B - _ + frobInner C C
    rw [e, frobInner_add_right', frobInner_symm' (B + _) B, frobInner_add_right',
      frobInner_smul_right', frobInner_smul_right', frobInner_symm' (B + (-1 : ℝ) • C) C, frobInner_add_right',
      frobInner_smul_right', frobInner_symm' B C]
    ring
  have h2 : 0 ≤ ∑ k ∈ s, w k * frobNormSq (A k - S) := Finset.sum_nonneg fun k hk => mul_nonneg (hw k hk) (h0 _)
  have h5 : ∑ k ∈ s, w k * frobNormSq (A k - S) =
      ∑ k ∈ s, w k * frobNormSq (A k) - 2 * ∑ k ∈ s, w k * frobInner S (A k) + (∑ k ∈ s, w k) * frobNormSq S := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [hsub]; ring
  rw [h5, h3, h1] at h2
  have h6 : ∑ k ∈ s, w k * frobNormSq (A k) ≤ ∑ k ∈ s, w k * ε :=
    Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hA k hk) (hw k hk)
  rw [← Finset.sum_mul, h1, one_mul] at h6
  linarith

/-! ### 3. The law -/

/-- The field turned by the adjoint action in the colors. -/
noncomputable def exa_rot {S : Type*} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (g : M.G)
    (Z : EuclideanSpace ℝ (S × Fin M.dim)) : EuclideanSpace ℝ (S × Fin M.dim) :=
  WithLp.toLp 2 fun p => exa_ad T g (fun b => Z (p.1, b)) p.2

lemma exa_rot_apply {S : Type*} (g : M.G) (Z : EuclideanSpace ℝ (S × Fin M.dim)) (x : S) :
    (fun a => exa_rot T g Z (x, a)) = exa_ad T g fun a => Z (x, a) := rfl

lemma exa_rot_meas {S : Type} [Fintype S] (g : M.G) : Measurable (exa_rot (S := S) T g) := by
  unfold exa_rot
  simp only [exa_ad_apply]
  fun_prop

/-- **A Gaussian law with independent colors is invariant under the adjoint action.** -/
lemma exa_gauss_ad (hT : IsLieFrame M T) (g : M.G) {S : Type} [Fintype S] [DecidableEq S] (c : S → S → ℝ)
    (hS : (Matrix.of fun p p' : S × Fin M.dim => if p.2 = p'.2 then c p.1 p'.1 else 0).PosSemidef) :
    (multivariateGaussian 0 (Matrix.of fun p p' : S × Fin M.dim => if p.2 = p'.2 then c p.1 p'.1 else 0)).map
      (exa_rot T g) = multivariateGaussian 0 (Matrix.of fun p p' : S × Fin M.dim =>
        if p.2 = p'.2 then c p.1 p'.1 else 0) := by
  set Sg := Matrix.of fun p p' : S × Fin M.dim => if p.2 = p'.2 then c p.1 p'.1 else 0 with hSg
  have hmeas : Measurable (exa_rot (S := S) T g) := exa_rot_meas g
  have : IsProbabilityMeasure ((multivariateGaussian 0 Sg).map (exa_rot T g)) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine Measure.ext_of_charFun ?_
  funext t
  let s : EuclideanSpace ℝ (S × Fin M.dim) := WithLp.toLp 2 fun p => exa_ad T g⁻¹ (fun a => t (p.1, a)) p.2
  have hin : ∀ Z : EuclideanSpace ℝ (S × Fin M.dim), inner ℝ (exa_rot T g Z) t = inner ℝ Z s := by
    intro Z
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, s, exa_rot, exa_ad_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul, adCoord_inv]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  have h1 : charFun ((multivariateGaussian 0 Sg).map (exa_rot T g)) t = charFun (multivariateGaussian 0 Sg) s := by
    rw [charFun_apply, charFun_apply, integral_map hmeas.aemeasurable (by fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
    simp only [hin]
  rw [h1, charFun_multivariateGaussian hS, charFun_multivariateGaussian hS]
  have h2 : s.ofLp ⬝ᵥ Sg *ᵥ s.ofLp = t.ofLp ⬝ᵥ Sg *ᵥ t.ofLp := by
    have key : ∀ w : EuclideanSpace ℝ (S × Fin M.dim), w.ofLp ⬝ᵥ Sg *ᵥ w.ofLp =
        ∑ x, ∑ y, c x y * ∑ a, w (x, a) * w (y, a) := fun w => by
      simp only [dotProduct, Matrix.mulVec, hSg, Matrix.of_apply]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => by ring
    rw [key, key]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    congr 1
    exact exa_ad_dot hT g⁻¹ (fun a => t (x, a)) fun a => t (y, a)
  rw [h2]
  simp

end PCMMassGap
