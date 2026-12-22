-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeExtractGeom30B
public import PCMMassGap.Proofs.ConcreteCellHigherDerivs29
import Mathlib

/-!
# Section 3, extraction: normalized derivatives of the relative matrices

For a fixed matrix `B` the function `q ↦ ⟨B, q_x q_0⁻¹ - 1⟩` has eight normalized derivatives of size
`C t (1 + |x|)^64` on the configurations with `|q_x - q_0| ≤ 4 t (1 + |x|)`. Along an affine field it
vanishes at the identity and its derivative there is `⟨B, x₁ A₁ + x₂ A₂⟩`.
-/

@[expose] public section

namespace PCMMassGap

namespace Extract

open scoped BigOperators Matrix ContDiff
open Classical

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-- The pairing of `B` with the relative matrix of `x`. -/
noncomputable def rel (M : PCMGroupRep) (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (x : LatticeSite) (q : LatticeSite → M.G) : ℝ :=
  frobInner B (M.ρ (q x) * (M.ρ (q (0, 0)))ᴴ - 1)

/-- Element of the Lie algebra with coordinates `y`. -/
noncomputable def lie (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (y : Fin M.dim → ℝ) :
    Matrix (Fin M.repDim) (Fin M.repDim) ℂ := ∑ a, (y a : ℂ) • T a

lemma rho_star (M : PCMGroupRep) (g : M.G) : (M.ρ g)ᴴ = M.ρ g⁻¹ := by
  have h1 : M.ρ g⁻¹ * M.ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  calc (M.ρ g)ᴴ = (M.ρ g)ᴴ * (M.ρ g * M.ρ g⁻¹) := by rw [← map_mul, mul_inv_cancel, map_one, mul_one]
    _ = M.ρ g⁻¹ := by rw [← mul_assoc, M.ρ_unitary, one_mul]

lemma rho_rel (M : PCMGroupRep) (u v : M.G) : M.ρ u * (M.ρ v)ᴴ = M.ρ (u * v⁻¹) := by
  rw [rho_star, map_mul]

lemma frobInner_add_right' {N : ℕ} (B X Y : Matrix (Fin N) (Fin N) ℂ) :
    frobInner B (X + Y) = frobInner B X + frobInner B Y := by
  unfold frobInner; rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]

lemma frobInner_smul_right' {N : ℕ} (c : ℝ) (B X : Matrix (Fin N) (Fin N) ℂ) :
    frobInner B (c • X) = c * frobInner B X := by
  unfold frobInner
  rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]

/-- Pairing with `B` as a linear form. -/
noncomputable def pairL {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] ℝ where
  toFun := frobInner B
  map_add' := frobInner_add_right' B
  map_smul' c X := by rw [frobInner_smul_right']; rfl

lemma abs_rel_le_chord (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (x : LatticeSite)
    (q : LatticeSite → M.G) :
    |rel M B x q| ≤ Real.sqrt (frobNormSq B) * M.chordDist (q x) (q (0, 0)) := by
  have h := abs_frobInner_le_sqrt_mul B (M.ρ (q x) * (M.ρ (q (0, 0)))ᴴ - 1)
  have h2 : Real.sqrt (frobNormSq (M.ρ (q x) * (M.ρ (q (0, 0)))ᴴ - 1)) =
      M.chordDist (q x) (q (0, 0)) := by
    have h3 := chordDist_mul_right M (q x) (q (0, 0)) (q (0, 0))⁻¹
    rw [mul_inv_cancel] at h3
    rw [← h3, rho_rel]
    unfold PCMGroupRep.chordDist
    rw [map_one]
  rwa [h2] at h

lemma abs_rel_le (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (x : LatticeSite) (q : LatticeSite → M.G) :
    |rel M B x q| ≤ Real.sqrt (frobNormSq B) * (2 * Real.sqrt M.repDim) :=
  (abs_rel_le_chord B x q).trans (mul_le_mul_of_nonneg_left (chordDist_le_two_sqrt_repDim M _ _)
    (Real.sqrt_nonneg _))

lemma lie_neg (y : Fin M.dim → ℝ) : lie T (-y) = -lie T y := by
  unfold lie; simp [Finset.sum_neg_distrib]

lemma IsLieFrame.lie_skew (hT : IsLieFrame M T) (y : Fin M.dim → ℝ) : (lie T y)ᴴ = -lie T y := by
  unfold lie
  rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_smul, hT.skew, Complex.star_def, Complex.conj_ofReal, smul_neg]

lemma expG_neg (hT : IsLieFrame M T) (y : Fin M.dim → ℝ) : expG M T (-y) = (expG M T y)⁻¹ := by
  apply M.ρ_faithful
  have h1 : M.ρ (expG M T (-y)) = NormedSpace.exp (-lie T y) := by rw [hT.rho_expG]; exact congrArg _ (lie_neg y)
  have h2 : M.ρ (expG M T y) = NormedSpace.exp (lie T y) := hT.rho_expG y
  have h3 : NormedSpace.exp (-lie T y) * NormedSpace.exp (lie T y) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl (lie T y))), neg_add_cancel,
      NormedSpace.exp_zero]
  rw [← h1, ← h2, ← map_mul] at h3
  rw [eq_inv_of_mul_eq_one_left (M.ρ_faithful (h3.trans (map_one M.ρ).symm))]

section Smooth

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable (M) in
/-- The matrix algebra. -/
abbrev Mat : Type := Matrix (Fin M.repDim) (Fin M.repDim) ℂ

/-- Pairs of coordinate vectors. -/
abbrev Two (M : PCMGroupRep) : Type := (Fin M.dim → ℝ) × (Fin M.dim → ℝ)

/-- The map `lie` as a continuous linear map. -/
noncomputable def lieL (T : Fin M.dim → Mat M) : (Fin M.dim → ℝ) →L[ℝ] Mat M :=
  LinearMap.toContinuousLinearMap
    { toFun := lie T
      map_add' := fun x y => by
        unfold lie; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by rw [Pi.add_apply, Complex.ofReal_add, add_smul]
      map_smul' := fun c x => by
        unfold lie; rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun a _ => by
          rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul]; rfl }

lemma lieL_apply (y : Fin M.dim → ℝ) : lieL T y = lie T y := rfl

lemma contDiff_expMat : ContDiff ℝ ω (fun X : Mat M => NormedSpace.exp X) :=
  AnalyticOnNhd.contDiff fun x _ => NormedSpace.exp_analytic x

/-- The function `(ξ, ζ) ↦ ⟨B, exp(ξ) U exp(-ζ)⟩`. -/
noncomputable def sandwich (T : Fin M.dim → Mat M) (B U : Mat M) (p : Two M) : ℝ :=
  frobInner B (NormedSpace.exp (lie T p.1) * U * NormedSpace.exp (lie T (-p.2)))

lemma contDiff_sandwich (T : Fin M.dim → Mat M) (B U : Mat M) : ContDiff ℝ ω (sandwich T B U) := by
  have h1 : ContDiff ℝ ω fun p : Two M => NormedSpace.exp (lieL T p.1) :=
    contDiff_expMat.comp ((lieL T).contDiff.comp contDiff_fst)
  have h2 : ContDiff ℝ ω fun p : Two M => NormedSpace.exp (lieL T (-p.2)) :=
    contDiff_expMat.comp ((lieL T).contDiff.comp contDiff_snd.neg)
  exact (LinearMap.toContinuousLinearMap (pairL B)).contDiff.comp ((h1.mul contDiff_const).mul h2)

end Smooth

/-- The matrix units and their multiples by `i`. -/
noncomputable def unitMat (N : ℕ) (k : Fin N × Fin N × Bool) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.single k.1 k.2.1 (if k.2.2 then Complex.I else 1)

/-- Real coordinates of a matrix. -/
noncomputable def coordMat {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (k : Fin N × Fin N × Bool) : ℝ :=
  if k.2.2 then (U k.1 k.2.1).im else (U k.1 k.2.1).re

lemma eq_sum_unitMat {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) :
    U = ∑ k, coordMat U k • unitMat N k := by
  ext i j
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply,
    unitMat, coordMat, Matrix.single_apply, ite_true, Bool.false_eq_true, ite_false]
  rw [Finset.sum_eq_single i (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [ha])
    (fun h => absurd (Finset.mem_univ i) h),
    Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ j) h)]
  simp only [and_self, ite_true, Complex.real_smul, mul_one]
  rw [add_comm]
  exact (Complex.re_add_im _).symm

lemma sandwich_sum (B U : Mat M) (p : Two M) :
    sandwich T B U p = ∑ k, coordMat U k * sandwich T B (unitMat _ k) p := by
  unfold sandwich
  conv_lhs => rw [eq_sum_unitMat U]
  rw [Finset.mul_sum, Finset.sum_mul]
  have h := map_sum (pairL B) (fun k => NormedSpace.exp (lie T p.1) * coordMat U k • unitMat _ k *
    NormedSpace.exp (lie T (-p.2))) Finset.univ
  refine h.trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [Matrix.mul_smul, Matrix.smul_mul]
  exact (pairL B).map_smul _ _

lemma abs_coordMat_le (u : M.G) (k : Fin M.repDim × Fin M.repDim × Bool) : |coordMat (M.ρ u) k| ≤ 1 := by
  have h1 := congrFun (congrFun (M.ρ_unitary u) k.2.1) k.2.1
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have h2 := congrArg Complex.re h1
  rw [Complex.re_sum, Complex.one_re] at h2
  have h3 : ∀ i, ((M.ρ u)ᴴ k.2.1 i * M.ρ u i k.2.1).re = Complex.normSq (M.ρ u i k.2.1) := fun i => by
    rw [Matrix.conjTranspose_apply, Complex.normSq_apply]; simp
  simp only [h3] at h2
  have h4 : Complex.normSq (M.ρ u k.1 k.2.1) ≤ 1 := by
    rw [← h2]
    exact Finset.single_le_sum (f := fun i => Complex.normSq (M.ρ u i k.2.1))
      (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ k.1)
  rw [Complex.normSq_apply] at h4
  unfold coordMat
  split_ifs
  · exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [mul_self_nonneg (M.ρ u k.1 k.2.1).re])
  · exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [mul_self_nonneg (M.ρ u k.1 k.2.1).im])

lemma rel_move (hT : IsLieFrame M T) (B : Mat M) (x : LatticeSite) {r : ℕ}
    (v : Fin r → LatticeSite → Fin M.dim → ℝ) (q : LatticeSite → M.G) (θ : Fin r → ℝ) :
    rel M B x (moveCfg M T v θ q) = sandwich T B (M.ρ (q x * (q (0, 0))⁻¹))
      (fun a => ∑ i, θ i * v i x a, fun a => ∑ i, θ i * v i (0, 0) a) - frobInner B 1 := by
  have h1 : moveCfg M T v θ q x * (moveCfg M T v θ q (0, 0))⁻¹ =
      expG M T (fun a => ∑ i, θ i * v i x a) * (q x * (q (0, 0))⁻¹) *
        expG M T (-fun a => ∑ i, θ i * v i (0, 0) a) := by
    unfold moveCfg
    rw [expG_neg hT]
    group
  unfold rel
  rw [rho_rel, h1, map_mul, map_mul, hT.rho_expG, hT.rho_expG]
  have h2 : ∀ X : Mat M, frobInner B (X - 1) = frobInner B X - frobInner B 1 := fun X =>
    (pairL B).map_sub X 1
  rw [h2]
  rfl

/-- The directions as a linear map of the parameters. -/
noncomputable def dirL {r : ℕ} (v w : Fin r → Fin M.dim → ℝ) : (Fin r → ℝ) →L[ℝ] Two M :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => (fun a => ∑ i, θ i * v i a, fun a => ∑ i, θ i * w i a)
      map_add' := fun θ θ' => by
        ext a <;> simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c θ => by
        ext a <;> simp [Finset.mul_sum, mul_assoc] }

lemma dirL_apply {r : ℕ} (v w : Fin r → Fin M.dim → ℝ) (θ : Fin r → ℝ) :
    dirL v w θ = (fun a => ∑ i, θ i * v i a, fun a => ∑ i, θ i * w i a) := rfl

lemma dirL_single {r : ℕ} (v w : Fin r → Fin M.dim → ℝ) (i : Fin r) :
    dirL v w (Pi.single i 1) = (v i, w i) := by
  rw [dirL_apply]
  ext a <;> simp [Pi.single_apply]

/-- The relative matrices have eight normalized derivatives. -/
theorem exists_c8_rel (hT : IsLieFrame M T) (B : Mat M) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ (x : LatticeSite) (dom : Set (LatticeSite → M.G)),
      (∀ q ∈ dom, M.chordDist (q x) (q (0, 0)) ≤ 4 * t * (1 + latNorm x)) →
      C8Bound M T latNorm t dom (rel M B x) (C * t * (1 + latNorm x) ^ 64) := by
  let D : ℕ → ℝ := fun r => ∑ k, ‖iteratedFDeriv ℝ r (sandwich T B (unitMat _ k)) 0‖
  let C₂ : ℝ := ∑ r ∈ Finset.range 9, D r
  have hD : ∀ r, 0 ≤ D r := fun r => Finset.sum_nonneg fun k _ => norm_nonneg _
  have hC₂ : 0 ≤ C₂ := Finset.sum_nonneg fun r _ => hD r
  refine ⟨Real.sqrt (frobNormSq B) * 4 + C₂, by positivity, fun t ht ht1 x dom hdom => ?_⟩
  have hx : 0 ≤ latNorm x := latNorm_nonneg x
  set y := 1 + latNorm x with hy
  have hy1 : 1 ≤ y := by linarith
  have hy64 : y ≤ y ^ 64 := le_self_pow₀ hy1 (by norm_num)
  have key : ∀ (r : ℕ) (v : Fin r → LatticeSite → Fin M.dim → ℝ), (∀ i, DirectionLe latNorm t (v i)) →
      ∀ q ∈ dom, ContDiffAt ℝ 8 (fun θ : Fin r → ℝ => rel M B x (moveCfg M T v θ q)) 0 ∧
        (r ≤ 8 → |iteratedFDeriv ℝ r (fun θ : Fin r → ℝ => rel M B x (moveCfg M T v θ q)) 0
          (fun i => Pi.single i 1)| ≤ (Real.sqrt (frobNormSq B) * 4 + C₂) * t * y ^ 64) := by
    intro r v hv q hq
    set U := M.ρ (q x * (q (0, 0))⁻¹)
    set J := dirL (M := M) (fun i => v i x) (fun i => v i (0, 0))
    have hF : (fun θ : Fin r → ℝ => rel M B x (moveCfg M T v θ q)) =
        (fun p => sandwich T B U p - frobInner B 1) ∘ J := by
      funext θ; rw [rel_move hT]; rfl
    have hG : ContDiff ℝ 8 (sandwich T B U) := (contDiff_sandwich T B U).of_le le_top
    have hG' : ContDiff ℝ 8 (fun p => sandwich T B U p - frobInner B 1) := hG.sub contDiff_const
    rw [hF]
    refine ⟨(hG'.comp J.contDiff).contDiffAt, fun hr => ?_⟩
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · rw [iteratedFDeriv_zero_apply, ← hF]
      simp only
      have h2 : moveCfg M T v 0 q = q := moveCfg_zero v q
      rw [h2]
      refine (abs_rel_le_chord B x q).trans ?_
      have h3 := hdom q hq
      calc Real.sqrt (frobNormSq B) * M.chordDist (q x) (q (0, 0))
          ≤ Real.sqrt (frobNormSq B) * (4 * t * y) := by gcongr
        _ = Real.sqrt (frobNormSq B) * 4 * t * y := by ring
        _ ≤ (Real.sqrt (frobNormSq B) * 4 + C₂) * t * y ^ 64 := by
            gcongr
            exact le_add_of_nonneg_right (by positivity)
    · have h2 : iteratedFDeriv ℝ r (fun p => sandwich T B U p - frobInner B 1) 0 =
          iteratedFDeriv ℝ r (sandwich T B U) 0 := by
        have h3 := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := r) (x := (0 : Two M)) (f := sandwich T B U)
          (g := fun _ : Two M => -frobInner B 1) (hG.contDiffAt.of_le (by exact_mod_cast hr)) contDiffAt_const
        rw [iteratedFDeriv_const_of_ne hr0.ne', Pi.zero_apply, add_zero] at h3
        exact h3
      rw [iteratedFDeriv_comp_linear_at J hG'.contDiffAt hr, map_zero, h2]
      have h4 : ‖iteratedFDeriv ℝ r (sandwich T B U) 0‖ ≤ D r := by
        have e1 : sandwich T B U = fun p => ∑ k, coordMat U k * sandwich T B (unitMat _ k) p :=
          funext fun p => sandwich_sum B U p
        have hk : ∀ k, ContDiffAt ℝ r (sandwich T B (unitMat _ k)) 0 := fun k =>
          ((contDiff_sandwich T B _).of_le le_top).contDiffAt
        rw [e1, iteratedFDeriv_fun_sum_apply fun k _ => contDiffAt_const.mul (hk k)]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        have h5 := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := r) (a := coordMat U k) (hk k)
        have h6 : (fun p => coordMat U k * sandwich T B (unitMat _ k) p) =
            coordMat U k • sandwich T B (unitMat _ k) := rfl
        rw [h6, h5, norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (abs_coordMat_le _ k)
      set z : Fin r → Two M := fun i => J (Pi.single i 1)
      have hz : ∀ i, ‖z i‖ ≤ t * y ^ 8 := fun i => by
        have e : z i = (v i x, v i (0, 0)) := dirL_single _ _ i
        have hb : ∀ s : LatticeSite, latNorm s ≤ latNorm x → ‖v i s‖ ≤ t * y ^ 8 := fun s hs => by
          rw [pi_norm_le_iff_of_nonneg (by positivity)]
          intro a
          have h5 := hv i s
          have h6 : v i s a ^ 2 ≤ (t * (1 + latNorm s) ^ 8) ^ 2 :=
            (Finset.single_le_sum (f := fun a => v i s a ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ a)).trans h5
          have hs0 := latNorm_nonneg s
          have h7 := abs_le_of_sq_le_sq h6 (by positivity)
          exact h7.trans (by gcongr; linarith)
        rw [e, Prod.norm_def]
        exact max_le (hb x le_rfl) (hb (0, 0) (by rw [latNorm_zero]; exact hx))
      have h6 := (iteratedFDeriv ℝ r (sandwich T B U) 0).le_opNorm z
      have h7 : ∏ i, ‖z i‖ ≤ (t * y ^ 8) ^ r := by
        refine (prod_le_prod_nonneg _ (fun i _ => norm_nonneg _) fun i _ => hz i).trans ?_
        simp
      have h8 : (t * y ^ 8) ^ r ≤ t * y ^ 64 := by
        rw [mul_pow, ← pow_mul]
        exact mul_le_mul (pow_le_of_le_one ht.le ht1 hr0.ne')
          (pow_le_pow_right₀ hy1 (by omega)) (by positivity) ht.le
      have h9 : D r ≤ C₂ := Finset.single_le_sum (f := D) (fun r _ => hD r) (Finset.mem_range.mpr (by omega))
      calc |(iteratedFDeriv ℝ r (sandwich T B U) 0).compContinuousLinearMap
            (fun _ => J) (fun i => Pi.single i 1)|
          ≤ ‖iteratedFDeriv ℝ r (sandwich T B U) 0‖ * ∏ i, ‖z i‖ := h6
        _ ≤ C₂ * (t * y ^ 64) := mul_le_mul (h4.trans h9) (h7.trans h8)
            (Finset.prod_nonneg fun i _ => norm_nonneg _) hC₂
        _ = C₂ * t * y ^ 64 := by ring
        _ ≤ (Real.sqrt (frobNormSq B) * 4 + C₂) * t * y ^ 64 := by
            gcongr
            exact le_add_of_nonneg_left (by positivity)
  first
    | exact fun r v hv q hq => key r v hv q hq
    | exact fun r hr v hv q hq => ⟨(key r v hv q hq).1, (key r v hv q hq).2 hr⟩

section Affine

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ### Along affine fields -/

lemma rel_affine (hT : IsLieFrame M T) (B : Mat M) (x : LatticeSite) (A₁ A₂ : Fin M.dim → ℝ) (θ : ℝ) :
    rel M B x (fun x => expG M T (fun a => θ * ((x.1 : ℝ) * A₁ a + (x.2 : ℝ) * A₂ a))) =
      frobInner B (NormedSpace.exp (θ • lie T (fun a => (x.1 : ℝ) * A₁ a + (x.2 : ℝ) * A₂ a)) - 1) := by
  unfold rel
  have h0 : (fun a : Fin M.dim => θ * (((0 : ℤ) : ℝ) * A₁ a + ((0 : ℤ) : ℝ) * A₂ a)) = 0 := by
    funext a; simp
  simp only
  rw [h0, expG_zero, map_one, Matrix.conjTranspose_one, mul_one, hT.rho_expG]
  congr 3
  exact (lieL T).map_smul θ _

lemma contDiff_rel_affine (hT : IsLieFrame M T) (B : Mat M) (x : LatticeSite) (A₁ A₂ : Fin M.dim → ℝ) :
    ContDiff ℝ ω fun θ : ℝ =>
      rel M B x (fun x => expG M T (fun a => θ * ((x.1 : ℝ) * A₁ a + (x.2 : ℝ) * A₂ a))) := by
  simp_rw [rel_affine hT]
  exact (LinearMap.toContinuousLinearMap (pairL B)).contDiff.comp
    ((contDiff_expMat.comp (contDiff_id.smul contDiff_const)).sub contDiff_const)

lemma deriv_rel_affine (hT : IsLieFrame M T) (B : Mat M) (x : LatticeSite) (A₁ A₂ : Fin M.dim → ℝ) :
    deriv (fun θ : ℝ =>
      rel M B x (fun x => expG M T (fun a => θ * ((x.1 : ℝ) * A₁ a + (x.2 : ℝ) * A₂ a)))) 0 =
      frobInner B (lie T (fun a => (x.1 : ℝ) * A₁ a + (x.2 : ℝ) * A₂ a)) := by
  simp_rw [rel_affine hT]
  set X := lie T (fun a => (x.1 : ℝ) * A₁ a + (x.2 : ℝ) * A₂ a)
  have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0).sub_const 1
  have h1 := (LinearMap.toContinuousLinearMap (pairL B)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h1
  exact h1.deriv

lemma rel_affine_zero (B : Mat M) (x : LatticeSite) (A₁ A₂ : Fin M.dim → ℝ) :
    rel M B x (fun x => expG M T (fun a => (0 : ℝ) * ((x.1 : ℝ) * A₁ a + (x.2 : ℝ) * A₂ a))) = 0 := by
  have h0 : ∀ x : LatticeSite, expG M T (fun a => (0 : ℝ) * ((x.1 : ℝ) * A₁ a + (x.2 : ℝ) * A₂ a)) = 1 :=
    fun x => by rw [← expG_zero M T]; congr 1; funext a; simp
  have h1 : (fun x : LatticeSite => expG M T (fun a => (0 : ℝ) * ((x.1 : ℝ) * A₁ a + (x.2 : ℝ) * A₂ a))) =
      fun _ => 1 := funext h0
  rw [h1]
  simp [rel, frobInner]

end Affine

end Extract

end PCMMassGap
