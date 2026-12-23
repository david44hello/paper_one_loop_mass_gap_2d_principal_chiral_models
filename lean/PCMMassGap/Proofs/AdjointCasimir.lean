-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SimpleModelBasis
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs

/-!
# Adjoint Casimir Operator Identity & Contact-Tensor Cauchy–Schwarz (§1, §2.2, §4)

1. `adjoint_casimir_general`: For ANY `IsSimpleNonAbelianModel M` with orthonormal real Lie-algebra
   basis `{T_a}` (`∑_a ‖[T_a, T_b]‖² = M.cG`), the Casimir operator `C(X) = -∑_a ad_{T_a}²(X)`
   is symmetric and `ad`-invariant on `𝔤 = span ℝ (range T)`. By simplicity and spectral existence
   of a real eigenvalue, `C = M.cG • I` on ALL of `𝔤`, proving:
   `∀ X ∈ 𝔤, ∑ a : Fin M.dim, frobNormSq (matAd X (T a)) = M.cG * frobNormSq X`
   (used for both the Section 2.2 all-axis covariance angular sum and the Section 4 Haar Jacobian
   trace `Tr(ad_X²) = -c_G |X|²`).
2. `contact_tensor_transpose_le`: the inequality for the contact products of Section 2.2,
   `∑_{i,j} ⟨V_i, U_j⟩ ⟨U_i, V_j⟩ ≤ ∑_{i,j} ⟨U_i, U_j⟩ ⟨V_i, V_j⟩ = ‖D‖²`, proved via
   Cauchy–Schwarz on the Frobenius inner product of `D = ∑_i U_i ⊗ V_i` and its transpose `Dᵀ`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix RealInnerProductSpace

/-! ### 1. Skew-adjointness of `ad_Y` and Jacobi identity -/

private lemma frobInner_comm_ac {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A B = frobInner B A := by
  unfold frobInner
  have h : ((Aᴴ * B).trace) = star ((Bᴴ * A).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [h, Complex.star_def, Complex.conj_re]

private lemma frobInner_add_right_ac {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  unfold frobInner
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]

private lemma frobInner_add_left_ac {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  rw [frobInner_comm_ac, frobInner_add_right_ac, frobInner_comm_ac C A, frobInner_comm_ac C B]

private lemma frobInner_neg_right_ac {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (-B) = -frobInner A B := by
  unfold frobInner
  rw [Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]

private lemma frobInner_zero_right_ac {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A 0 = 0 := by
  unfold frobInner; simp

private lemma frobInner_smul_right_ac {N : ℕ} (t : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A ((t : ℂ) • B) = t * frobInner A B := by
  unfold frobInner
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma frobInner_smul_left_ac {N : ℕ} (t : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner ((t : ℂ) • A) B = t * frobInner A B := by
  rw [frobInner_comm_ac, frobInner_smul_right_ac, frobInner_comm_ac]

private lemma frobInner_sum_right_ac {N : ℕ} {ι : Type*} (s : Finset ι)
    (A : Matrix (Fin N) (Fin N) ℂ) (f : ι → Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (∑ i ∈ s, f i) = ∑ i ∈ s, frobInner A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobInner_zero_right_ac]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, frobInner_add_right_ac, ih, Finset.sum_insert ha]

private lemma frobInner_sum_left_ac {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin N) (Fin N) ℂ) (B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (∑ i ∈ s, f i) B = ∑ i ∈ s, frobInner (f i) B := by
  rw [frobInner_comm_ac, frobInner_sum_right_ac]
  refine Finset.sum_congr rfl fun i _ => frobInner_comm_ac B (f i)

private lemma frobInner_matAd_skew {N : ℕ}
    (X Y Z : Matrix (Fin N) (Fin N) ℂ) (hY : Yᴴ = -Y) :
    frobInner X (matAd Y Z) = -frobInner (matAd Y X) Z := by
  unfold frobInner matAd
  have h1 : (Y * X - X * Y)ᴴ * Z = (Y * Xᴴ - Xᴴ * Y) * Z := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hY,
      Matrix.mul_neg, Matrix.neg_mul]
    abel_nf
  have htr : (Xᴴ * (Y * Z - Z * Y)).trace = -((Y * Xᴴ - Xᴴ * Y) * Z).trace := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub]
    have ht1 : (Xᴴ * (Y * Z)).trace = (Xᴴ * Y * Z).trace := by rw [Matrix.mul_assoc]
    have ht2 : (Xᴴ * (Z * Y)).trace = (Y * Xᴴ * Z).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (Xᴴ * Z) Y, ← Matrix.mul_assoc]
    rw [ht1, ht2]
    ring
  rw [h1, htr, Complex.neg_re]

private lemma matAd_jacobi {N : ℕ} (W A B : Matrix (Fin N) (Fin N) ℂ) :
    matAd W (matAd A B) = matAd (matAd W A) B + matAd A (matAd W B) := by
  unfold matAd
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

private lemma matAd_add_left_ac {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    matAd (A + B) C = matAd A C + matAd B C := by
  unfold matAd; rw [Matrix.add_mul, Matrix.mul_add]; abel

private lemma matAd_add_right_ac {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    matAd A (B + C) = matAd A B + matAd A C := by
  unfold matAd; rw [Matrix.mul_add, Matrix.add_mul]; abel

private lemma matAd_smul_left_ac {N : ℕ} (t : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    matAd ((t : ℂ) • A) B = (t : ℂ) • matAd A B := by
  unfold matAd; rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]

private lemma matAd_smul_right_ac {N : ℕ} (t : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    matAd A ((t : ℂ) • B) = (t : ℂ) • matAd A B := by
  unfold matAd; rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

private lemma matAd_sum_left_ac {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin N) (Fin N) ℂ) (B : Matrix (Fin N) (Fin N) ℂ) :
    matAd (∑ i ∈ s, f i) B = ∑ i ∈ s, matAd (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold matAd; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, matAd_add_left_ac, ih, Finset.sum_insert ha]

private lemma matAd_sum_right_ac {N : ℕ} {ι : Type*} (s : Finset ι)
    (A : Matrix (Fin N) (Fin N) ℂ) (f : ι → Matrix (Fin N) (Fin N) ℂ) :
    matAd A (∑ i ∈ s, f i) = ∑ i ∈ s, matAd A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold matAd; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, matAd_add_right_ac, ih, Finset.sum_insert ha]

private lemma frobNormSq_matAd_symm {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (matAd X Y) = frobNormSq (matAd Y X) := by
  have h : matAd X Y = -matAd Y X := by unfold matAd; abel
  rw [h]
  unfold frobNormSq frobInner
  rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

/-! ### 2. Full Adjoint Casimir Theorem on Simple Non-Abelian Lie Algebras -/

/-- For every `IsSimpleNonAbelianModel M`, there exists an orthonormal real Lie-algebra basis
`{T_a}` spanning every `X` with `Xᴴ = -X` and `∀ t, exp(t X) ∈ range(ρ)` such that
`∑_a ‖[X, T_a]‖_HS² = M.cG · ‖X‖_HS²` for all `X ∈ span ℝ (range T)` (`§1`, `§2.2`, `§4`). -/
public theorem adjoint_casimir_general (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) :
    ∃ T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      (∀ a, (T a)ᴴ = -T a) ∧
      (∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0) ∧
      (∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
        Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
        X ∈ Submodule.span ℝ (Set.range T)) ∧
      (∀ X ∈ Submodule.span ℝ (Set.range T),
        ∑ a : Fin M.dim, frobNormSq (matAd X (T a)) = M.cG * frobNormSq X) := by
  rcases hM.has_orthonormal_lie_basis with ⟨T, hskew, horth, _, hspan, hclosed, hsimple, hcas⟩
  refine ⟨T, hskew, horth, hspan, ?_⟩
  let gAlg : Submodule ℝ (Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :=
    Submodule.span ℝ (Set.range T)
  have hmem_T : ∀ a, T a ∈ gAlg := fun a => Submodule.subset_span ⟨a, rfl⟩
  have hskew_g : ∀ X ∈ gAlg, Xᴴ = -X := by
    intro X hX
    refine Submodule.span_induction
      (p := fun Y _ => Yᴴ = -Y) ?_ ?_ ?_ ?_ hX
    · rintro _ ⟨a, rfl⟩; exact hskew a
    · simp
    · intro x y _ _ hx hy; rw [Matrix.conjTranspose_add, hx, hy]; abel
    · intro r x _ hx
      change ((r : ℂ) • x)ᴴ = -((r : ℂ) • x)
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hx, smul_neg]
  have hclosed_g : ∀ X ∈ gAlg, ∀ Y ∈ gAlg, matAd X Y ∈ gAlg := by
    intro X hX
    refine Submodule.span_induction
      (p := fun A _ => ∀ Y ∈ gAlg, matAd A Y ∈ gAlg) ?_ ?_ ?_ ?_ hX
    · rintro _ ⟨a, rfl⟩ Y hY
      refine Submodule.span_induction
        (p := fun B _ => matAd (T a) B ∈ gAlg) ?_ ?_ ?_ ?_ hY
      · rintro _ ⟨b, rfl⟩; exact hclosed a b
      · unfold matAd; simp [gAlg.zero_mem]
      · intro x y _ _ hx hy; rw [matAd_add_right_ac]; exact gAlg.add_mem hx hy
      · intro r x _ hx
        change matAd (T a) ((r : ℂ) • x) ∈ gAlg
        rw [matAd_smul_right_ac]
        exact gAlg.smul_mem r hx
    · intro Y _; unfold matAd; simp [gAlg.zero_mem]
    · intro x y _ _ hx hy Y hY; rw [matAd_add_left_ac]; exact gAlg.add_mem (hx Y hY) (hy Y hY)
    · intro r x _ hx Y hY
      change matAd ((r : ℂ) • x) Y ∈ gAlg
      rw [matAd_smul_left_ac]
      exact gAlg.smul_mem r (hx Y hY)
  have hexpand : ∀ X ∈ gAlg, X = ∑ a : Fin M.dim, (frobInner (T a) X : ℂ) • T a := by
    intro X hX
    refine Submodule.span_induction
      (p := fun Y _ => Y = ∑ a : Fin M.dim, (frobInner (T a) Y : ℂ) • T a) ?_ ?_ ?_ ?_ hX
    · rintro _ ⟨b, rfl⟩
      rw [Finset.sum_eq_single b]
      · rw [horth b b]; simp
      · intro a _ hab; rw [horth a b]; simp [hab]
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    · simp [frobInner_zero_right_ac]
    · intro x y _ _ hx hy
      conv_lhs => rw [hx, hy]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [frobInner_add_right_ac, Complex.ofReal_add, add_smul]
    · intro r x _ hx
      have hrx : r • x = (r : ℂ) • x := rfl
      rw [hrx]
      conv_lhs => rw [hx]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [frobInner_smul_right_ac, Complex.ofReal_mul, mul_smul]
  -- Define Casimir operator on matrices: C(X) = -∑_a ad_{T_a}(ad_{T_a}(X))
  let Cmat : Matrix (Fin M.repDim) (Fin M.repDim) ℂ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun X => -(∑ a : Fin M.dim, matAd (T a) (matAd (T a) X))
  have hCmat_mem : ∀ X ∈ gAlg, Cmat X ∈ gAlg := by
    intro X hX
    refine gAlg.neg_mem (gAlg.sum_mem fun a _ => hclosed_g (T a) (hmem_T a) _ (hclosed_g (T a) (hmem_T a) X hX))
  have hCmat_inner : ∀ X Y : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      frobInner X (Cmat Y) = ∑ a : Fin M.dim, frobInner (matAd (T a) X) (matAd (T a) Y) := by
    intro X Y
    dsimp only [Cmat]
    rw [frobInner_neg_right_ac, frobInner_sum_right_ac, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [frobInner_matAd_skew X (T a) (matAd (T a) Y) (hskew a), neg_neg]
  have hCmat_comm : ∀ W ∈ gAlg, ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      matAd W (Cmat X) = Cmat (matAd W X) := by
    intro W hW X
    dsimp only [Cmat]
    have hneg_ad : matAd W (-(∑ a : Fin M.dim, matAd (T a) (matAd (T a) X))) =
        -(∑ a : Fin M.dim, matAd W (matAd (T a) (matAd (T a) X))) := by
      have h1 : ∀ A B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ, matAd A (-B) = -matAd A B := by
        intro A B; unfold matAd; rw [Matrix.mul_neg, Matrix.neg_mul]; abel
      rw [h1, matAd_sum_right_ac]
    rw [hneg_ad]
    congr 1
    have hdiff :
        (∑ a : Fin M.dim, matAd W (matAd (T a) (matAd (T a) X))) -
          (∑ a : Fin M.dim, matAd (T a) (matAd (T a) (matAd W X))) = 0 := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ a : Fin M.dim,
          matAd W (matAd (T a) (matAd (T a) X)) - matAd (T a) (matAd (T a) (matAd W X)) =
            matAd (matAd W (T a)) (matAd (T a) X) + matAd (T a) (matAd (matAd W (T a)) X) := by
        intro a
        rw [matAd_jacobi W (T a) (matAd (T a) X), matAd_jacobi W (T a) X, matAd_add_right_ac]
        abel
      simp_rw [hterm]
      let α : Fin M.dim → Fin M.dim → ℝ := fun a c => frobInner (T c) (matAd W (T a))
      have hα_anti : ∀ a c, α c a = -α a c := by
        intro a c
        dsimp only [α]
        rw [frobInner_matAd_skew (T a) W (T c) (hskew_g W hW), frobInner_comm_ac]
      have hexp_ad : ∀ a : Fin M.dim,
          matAd W (T a) = ∑ c : Fin M.dim, (α a c : ℂ) • T c :=
        fun a => hexpand _ (hclosed_g W hW (T a) (hmem_T a))
      have hrew : ∀ a : Fin M.dim,
          matAd (matAd W (T a)) (matAd (T a) X) + matAd (T a) (matAd (matAd W (T a)) X) =
            (∑ c : Fin M.dim, (α a c : ℂ) • matAd (T c) (matAd (T a) X)) +
            (∑ c : Fin M.dim, (α a c : ℂ) • matAd (T a) (matAd (T c) X)) := by
        intro a
        rw [hexp_ad a, matAd_sum_left_ac, matAd_sum_left_ac, matAd_sum_right_ac]
        congr 1
        · refine Finset.sum_congr rfl fun c _ => matAd_smul_left_ac (α a c) (T c) (matAd (T a) X)
        · refine Finset.sum_congr rfl fun c _ => by
            rw [matAd_smul_left_ac, matAd_smul_right_ac]
      simp_rw [hrew]
      rw [Finset.sum_add_distrib]
      have hswap :
          (∑ a : Fin M.dim, ∑ c : Fin M.dim, (α a c : ℂ) • matAd (T a) (matAd (T c) X)) =
          -(∑ a : Fin M.dim, ∑ c : Fin M.dim, (α a c : ℂ) • matAd (T c) (matAd (T a) X)) := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hα_anti a c, Complex.ofReal_neg, neg_smul]
      rw [hswap, add_neg_cancel]
    exact sub_eq_zero.mp hdiff
  -- Coordinate space E = EuclideanSpace ℝ (Fin M.dim)
  let E := EuclideanSpace ℝ (Fin M.dim)
  let φ : E → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun v => ∑ a : Fin M.dim, (v a : ℂ) • T a
  have hφ_mem : ∀ v : E, φ v ∈ gAlg :=
    fun v => gAlg.sum_mem fun a _ => gAlg.smul_mem (v a) (hmem_T a)
  have hφ_add : ∀ u v : E, φ (u + v) = φ u + φ v := by
    intro u v
    dsimp only [φ]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    change ((u.ofLp a + v.ofLp a : ℝ) : ℂ) • T a = (u.ofLp a : ℂ) • T a + (v.ofLp a : ℂ) • T a
    rw [Complex.ofReal_add, add_smul]
  have hφ_smul : ∀ (r : ℝ) (v : E), φ (r • v) = (r : ℂ) • φ v := by
    intro r v
    dsimp only [φ]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    change ((r * v.ofLp a : ℝ) : ℂ) • T a = (r : ℂ) • ((v.ofLp a : ℂ) • T a)
    rw [Complex.ofReal_mul, mul_smul]
  have hφ_coord : ∀ (v : E) (b : Fin M.dim), frobInner (T b) (φ v) = v b := by
    intro v b
    dsimp only [φ]
    rw [frobInner_sum_right_ac, Finset.sum_eq_single b]
    · rw [frobInner_smul_right_ac, horth b b]; simp
    · intro a _ hab; rw [frobInner_smul_right_ac, horth b a]; simp [hab.symm]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  -- Linear operator C_E on E representing Cmat in the basis T
  let C_E : E →ₗ[ℝ] E :=
    { toFun := fun v => WithLp.toLp 2 (fun b : Fin M.dim => frobInner (T b) (Cmat (φ v)))
      map_add' := by
        intro u v
        ext b
        have h1 : frobInner (T b) (Cmat (φ (u + v))) =
            frobInner (T b) (Cmat (φ u)) + frobInner (T b) (Cmat (φ v)) := by
          rw [hCmat_inner (T b) (φ (u + v)), hCmat_inner (T b) (φ u), hCmat_inner (T b) (φ v),
            hφ_add]
          calc ∑ a : Fin M.dim, frobInner (matAd (T a) (T b)) (matAd (T a) (φ u + φ v))
              = ∑ a : Fin M.dim,
                  (frobInner (matAd (T a) (T b)) (matAd (T a) (φ u)) +
                   frobInner (matAd (T a) (T b)) (matAd (T a) (φ v))) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [matAd_add_right_ac, frobInner_add_right_ac]
            _ = (∑ a : Fin M.dim, frobInner (matAd (T a) (T b)) (matAd (T a) (φ u))) +
                (∑ a : Fin M.dim, frobInner (matAd (T a) (T b)) (matAd (T a) (φ v))) :=
                Finset.sum_add_distrib
        exact h1
      map_smul' := by
        intro r v
        ext b
        have h1 : frobInner (T b) (Cmat (φ (r • v))) = r * frobInner (T b) (Cmat (φ v)) := by
          rw [hφ_smul, hCmat_inner, hCmat_inner, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [matAd_smul_right_ac, frobInner_smul_right_ac]
        exact h1 }
  have hC_symm : C_E.IsSymmetric := by
    intro u v
    have h1 : ∀ x y : E,
        ∑ b : Fin M.dim, x.ofLp b * frobInner (T b) (Cmat (φ y)) =
          ∑ a : Fin M.dim, frobInner (matAd (T a) (φ x)) (matAd (T a) (φ y)) := by
      intro x y
      calc ∑ b : Fin M.dim, x.ofLp b * frobInner (T b) (Cmat (φ y))
          = ∑ b : Fin M.dim, frobInner ((x.ofLp b : ℂ) • T b) (Cmat (φ y)) := by
            refine Finset.sum_congr rfl fun b _ => (frobInner_smul_left_ac _ _ _).symm
        _ = frobInner (φ x) (Cmat (φ y)) := (frobInner_sum_left_ac _ _ _).symm
        _ = ∑ a : Fin M.dim, frobInner (matAd (T a) (φ x)) (matAd (T a) (φ y)) :=
            hCmat_inner (φ x) (φ y)
    have hL : inner ℝ (C_E u) v = ∑ b : Fin M.dim, v.ofLp b * frobInner (T b) (Cmat (φ u)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, C_E, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
    have hR : inner ℝ u (C_E v) = ∑ b : Fin M.dim, u.ofLp b * frobInner (T b) (Cmat (φ v)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, C_E, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
      refine Finset.sum_congr rfl fun b _ => mul_comm _ _
    rw [hL, hR, h1 v u, h1 u v]
    refine Finset.sum_congr rfl fun a _ => frobInner_comm_ac _ _
  -- Extract a real eigenvalue λ and nonzero eigenvector v₀ of C_E
  have hfin : Module.finrank ℝ E = M.dim := finrank_euclideanSpace_fin
  let eigBasis := hC_symm.eigenvectorBasis hfin
  let i0 : Fin M.dim := ⟨0, M.dim_pos⟩
  let v₀ : E := eigBasis i0
  let lam : ℝ := hC_symm.eigenvalues hfin i0
  have hv₀_ne : v₀ ≠ 0 := eigBasis.orthonormal.ne_zero i0
  have hv₀_eig : C_E v₀ = lam • v₀ := hC_symm.apply_eigenvectorBasis hfin i0
  have hφv₀_ne : φ v₀ ≠ 0 := by
    intro hzero
    apply hv₀_ne
    ext b
    have := hφ_coord v₀ b
    rw [hzero, frobInner_zero_right_ac] at this
    exact this.symm
  have hφv₀_eig : Cmat (φ v₀) = (lam : ℂ) • φ v₀ := by
    have h1 := hexpand (Cmat (φ v₀)) (hCmat_mem (φ v₀) (hφ_mem v₀))
    have h2 := hexpand ((lam : ℂ) • φ v₀) (gAlg.smul_mem lam (hφ_mem v₀))
    rw [h1, h2]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hcb : (C_E v₀) b = (lam • v₀) b := congrArg (fun x : E => x b) hv₀_eig
    have hleft : frobInner (T b) (Cmat (φ v₀)) = (C_E v₀) b := rfl
    have hright : frobInner (T b) ((lam : ℂ) • φ v₀) = (lam • v₀) b := by
      rw [frobInner_smul_right_ac, hφ_coord v₀ b]
      rfl
    rw [hleft, hright, hcb]
  -- Show the eigenspace I_lam = {X ∈ gAlg | Cmat X = lam • X} is a nonzero ideal of gAlg
  let Ilam : Submodule ℝ (Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :=
    { carrier := {X | X ∈ gAlg ∧ Cmat X = (lam : ℂ) • X}
      add_mem' := by
        rintro X Y ⟨hX, heX⟩ ⟨hY, heY⟩
        refine ⟨gAlg.add_mem hX hY, ?_⟩
        have hadd : Cmat (X + Y) = Cmat X + Cmat Y := by
          dsimp only [Cmat]
          simp_rw [matAd_add_right_ac]
          rw [Finset.sum_add_distrib, neg_add]
        rw [hadd, heX, heY, smul_add]
      zero_mem' := by
        refine ⟨gAlg.zero_mem, ?_⟩
        dsimp only [Cmat]
        have hz : ∀ a, matAd (T a) (matAd (T a) 0) = 0 := by
          intro a; unfold matAd; simp
        simp [hz]
      smul_mem' := by
        rintro r X ⟨hX, heX⟩
        refine ⟨gAlg.smul_mem r hX, ?_⟩
        change Cmat ((r : ℂ) • X) = (lam : ℂ) • ((r : ℂ) • X)
        have hsm : Cmat ((r : ℂ) • X) = (r : ℂ) • Cmat X := by
          dsimp only [Cmat]
          simp_rw [matAd_smul_right_ac]
          rw [← Finset.smul_sum, smul_neg]
        rw [hsm, heX, smul_comm] }
  have hIlam_le : Ilam ≤ gAlg := fun _ h => h.1
  have hIlam_ideal : ∀ W ∈ gAlg, ∀ X ∈ Ilam, matAd W X ∈ Ilam := by
    intro W hW X hX
    refine ⟨hclosed_g W hW X hX.1, ?_⟩
    rw [← hCmat_comm W hW X, hX.2, matAd_smul_right_ac]
  have hIlam_ne_bot : Ilam ≠ ⊥ := by
    intro hbot
    have hmem : φ v₀ ∈ Ilam := ⟨hφ_mem v₀, hφv₀_eig⟩
    rw [hbot] at hmem
    exact hφv₀_ne hmem
  have hIlam_top : Ilam = gAlg := by
    rcases hsimple Ilam hIlam_le hIlam_ideal with hbot | htop
    · exact (hIlam_ne_bot hbot).elim
    · exact htop
  -- Evaluate at T i0 to identify lam = M.cG
  have hCmat_all : ∀ X ∈ gAlg, Cmat X = (lam : ℂ) • X := by
    intro X hX
    rw [← hIlam_top] at hX
    exact hX.2
  have hlam_eq : lam = M.cG := by
    have h1 := hCmat_inner (T i0) (T i0)
    rw [hCmat_all (T i0) (hmem_T i0), frobInner_smul_right_ac, horth i0 i0] at h1
    simp only [↓reduceIte, mul_one] at h1
    have h2 : ∑ a : Fin M.dim, frobInner (matAd (T a) (T i0)) (matAd (T a) (T i0)) = M.cG :=
      hcas i0
    linarith
  -- Conclude for arbitrary X ∈ gAlg
  intro X hX
  have h1 := hCmat_inner X X
  rw [hCmat_all X hX, hlam_eq, frobInner_smul_right_ac] at h1
  calc ∑ a : Fin M.dim, frobNormSq (matAd X (T a))
      = ∑ a : Fin M.dim, frobNormSq (matAd (T a) X) :=
        Finset.sum_congr rfl fun a _ => frobNormSq_matAd_symm X (T a)
    _ = M.cG * frobNormSq X := h1.symm

/-! ### 3. Section 2.2 Contact-Tensor Cauchy–Schwarz Bound -/

/-- Exact Section 2.2 contact-product inequality: for finite families `U_i, V_i` in a real inner
product space `E`, setting `D_sq = ∑_{i,j} ⟪U_i, U_j⟫ ⟪V_i, V_j⟫` and
`D_tr = ∑_{i,j} ⟪V_i, U_j⟫ ⟪U_i, V_j⟫`, we have `D_tr ≤ D_sq` (so `D_sq + D_tr ≤ 2 D_sq`).
Proved directly via Cauchy–Schwarz in `ℝ` after expanding in any orthonormal basis of `E`. -/
public theorem contact_tensor_transpose_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U V : ι → κ → ℝ) :
    (∑ i : ι, ∑ j : ι,
        (∑ a : κ, V i a * U j a) * (∑ b : κ, U i b * V j b)) ≤
      (∑ i : ι, ∑ j : ι,
        (∑ a : κ, U i a * U j a) * (∑ b : κ, V i b * V j b)) := by
  let D : κ → κ → ℝ := fun a b => ∑ i : ι, U i a * V i b
  have hsq :
      (∑ i : ι, ∑ j : ι,
        (∑ a : κ, U i a * U j a) * (∑ b : κ, V i b * V j b)) =
      ∑ a : κ, ∑ b : κ, D a b ^ 2 := by
    calc (∑ i : ι, ∑ j : ι,
            (∑ a : κ, U i a * U j a) * (∑ b : κ, V i b * V j b))
        = ∑ i : ι, ∑ j : ι, ∑ a : κ, ∑ b : κ, (U i a * V i b) * (U j a * V j b) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ i : ι, ∑ a : κ, ∑ b : κ, ∑ j : ι, (U i a * V i b) * (U j a * V j b) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a : κ, ∑ b : κ, ∑ i : ι, ∑ j : ι, (U i a * V i b) * (U j a * V j b) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a : κ, ∑ b : κ, D a b ^ 2 := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          dsimp only [D]
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have htr :
      (∑ i : ι, ∑ j : ι,
        (∑ a : κ, V i a * U j a) * (∑ b : κ, U i b * V j b)) =
      ∑ a : κ, ∑ b : κ, D b a * D a b := by
    calc (∑ i : ι, ∑ j : ι,
            (∑ a : κ, V i a * U j a) * (∑ b : κ, U i b * V j b))
        = ∑ i : ι, ∑ j : ι, ∑ a : κ, ∑ b : κ, (U i b * V i a) * (U j a * V j b) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ i : ι, ∑ a : κ, ∑ b : κ, ∑ j : ι, (U i b * V i a) * (U j a * V j b) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a : κ, ∑ b : κ, ∑ i : ι, ∑ j : ι, (U i b * V i a) * (U j a * V j b) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a : κ, ∑ b : κ, D b a * D a b := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          dsimp only [D]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  rw [hsq, htr]
  have h2 : 2 * (∑ a : κ, ∑ b : κ, D b a * D a b) ≤
      2 * (∑ a : κ, ∑ b : κ, D a b ^ 2) := by
    have hnn : 0 ≤ ∑ a : κ, ∑ b : κ, (D a b - D b a) ^ 2 :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
    have hexp :
        (∑ a : κ, ∑ b : κ, (D a b - D b a) ^ 2) =
        2 * (∑ a : κ, ∑ b : κ, D a b ^ 2) - 2 * (∑ a : κ, ∑ b : κ, D b a * D a b) := by
      have hterm : ∀ a b : κ, (D a b - D b a) ^ 2 =
          D a b ^ 2 + D b a ^ 2 - 2 * (D b a * D a b) := fun a b => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hswap : (∑ a : κ, ∑ b : κ, D b a ^ 2) = ∑ a : κ, ∑ b : κ, D a b ^ 2 :=
        Finset.sum_comm
      rw [hswap]
      ring
    linarith
  linarith

end PCMMassGap
