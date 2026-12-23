-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import PCMMassGap.Defs.Core

/-!
# The adjoint Casimir operator of a simple Lie algebra is a scalar (TeX lines 88 and 89)

Let `T` be a finite orthonormal family of skew-Hermitian matrices whose real span is closed under
the commutator and has no ideals except zero and itself. Then `-∑_a ad_{T_a}²` is a real multiple of
the identity on the span (Schur's lemma). So `∑_a ‖[T_a, T_b]‖²` does not depend on `b`, and it is
known as soon as its sum over `b` is known.

1. `casimir_const_of_total`: if the double sum over `a` and `b` is `d * c`, then the sum over `a` is
   `c` for every `b`.
2. `casimir_total_of_const`: the converse.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix RealInnerProductSpace

/-! ### 1. Algebra of the Frobenius product and of the commutator -/

private lemma cos_frobInner_comm {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A B = frobInner B A := by
  unfold frobInner
  have h : ((Aᴴ * B).trace) = star ((Bᴴ * A).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [h, Complex.star_def, Complex.conj_re]

private lemma cos_frobInner_add_right {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  unfold frobInner
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]

private lemma cos_frobInner_add_left {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  rw [cos_frobInner_comm, cos_frobInner_add_right, cos_frobInner_comm C A, cos_frobInner_comm C B]

private lemma cos_frobInner_neg_right {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (-B) = -frobInner A B := by
  unfold frobInner
  rw [Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]

private lemma cos_frobInner_zero_right {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A 0 = 0 := by
  unfold frobInner; simp

private lemma cos_frobInner_smul_right {N : ℕ} (t : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A ((t : ℂ) • B) = t * frobInner A B := by
  unfold frobInner
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma cos_frobInner_smul_left {N : ℕ} (t : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner ((t : ℂ) • A) B = t * frobInner A B := by
  rw [cos_frobInner_comm, cos_frobInner_smul_right, cos_frobInner_comm]

private lemma cos_frobInner_sum_right {N : ℕ} {ι : Type*} (s : Finset ι)
    (A : Matrix (Fin N) (Fin N) ℂ) (f : ι → Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (∑ i ∈ s, f i) = ∑ i ∈ s, frobInner A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cos_frobInner_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, cos_frobInner_add_right, ih, Finset.sum_insert ha]

private lemma cos_frobInner_sum_left {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin N) (Fin N) ℂ) (B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (∑ i ∈ s, f i) B = ∑ i ∈ s, frobInner (f i) B := by
  rw [cos_frobInner_comm, cos_frobInner_sum_right]
  refine Finset.sum_congr rfl fun i _ => cos_frobInner_comm B (f i)

private lemma cos_frobInner_matAd_skew {N : ℕ}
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

private lemma cos_matAd_jacobi {N : ℕ} (W A B : Matrix (Fin N) (Fin N) ℂ) :
    matAd W (matAd A B) = matAd (matAd W A) B + matAd A (matAd W B) := by
  unfold matAd
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

private lemma cos_matAd_add_left {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    matAd (A + B) C = matAd A C + matAd B C := by
  unfold matAd; rw [Matrix.add_mul, Matrix.mul_add]; abel

private lemma cos_matAd_add_right {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    matAd A (B + C) = matAd A B + matAd A C := by
  unfold matAd; rw [Matrix.mul_add, Matrix.add_mul]; abel

private lemma cos_matAd_smul_left {N : ℕ} (t : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    matAd ((t : ℂ) • A) B = (t : ℂ) • matAd A B := by
  unfold matAd; rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]

private lemma cos_matAd_smul_right {N : ℕ} (t : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    matAd A ((t : ℂ) • B) = (t : ℂ) • matAd A B := by
  unfold matAd; rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

private lemma cos_matAd_sum_left {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin N) (Fin N) ℂ) (B : Matrix (Fin N) (Fin N) ℂ) :
    matAd (∑ i ∈ s, f i) B = ∑ i ∈ s, matAd (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold matAd; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, cos_matAd_add_left, ih, Finset.sum_insert ha]

private lemma cos_matAd_sum_right {N : ℕ} {ι : Type*} (s : Finset ι)
    (A : Matrix (Fin N) (Fin N) ℂ) (f : ι → Matrix (Fin N) (Fin N) ℂ) :
    matAd A (∑ i ∈ s, f i) = ∑ i ∈ s, matAd A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold matAd; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, cos_matAd_add_right, ih, Finset.sum_insert ha]

/-! ### 2. Schur's lemma for the Casimir operator -/

/-- Schur's lemma for `-∑_a ad_{T_a}²` (TeX lines 88 and 89): on a simple Lie algebra with
orthonormal basis `T`, the sum `∑_a ‖[T_a, T_b]‖²` has the same value for every `b`. -/
private lemma cos_casimir_scalar {N d : ℕ} (T : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hsimple : ∀ I : Submodule ℝ (Matrix (Fin N) (Fin N) ℂ),
      I ≤ Submodule.span ℝ (Set.range T) →
      (∀ X ∈ Submodule.span ℝ (Set.range T), ∀ Y ∈ I, matAd X Y ∈ I) →
      I = ⊥ ∨ I = Submodule.span ℝ (Set.range T))
    (hd : 0 < d) :
    ∃ lam : ℝ, ∀ b, ∑ a : Fin d, frobNormSq (matAd (T a) (T b)) = lam := by
  let gAlg : Submodule ℝ (Matrix (Fin N) (Fin N) ℂ) :=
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
      · intro x y _ _ hx hy; rw [cos_matAd_add_right]; exact gAlg.add_mem hx hy
      · intro r x _ hx
        change matAd (T a) ((r : ℂ) • x) ∈ gAlg
        rw [cos_matAd_smul_right]
        exact gAlg.smul_mem r hx
    · intro Y _; unfold matAd; simp [gAlg.zero_mem]
    · intro x y _ _ hx hy Y hY; rw [cos_matAd_add_left]; exact gAlg.add_mem (hx Y hY) (hy Y hY)
    · intro r x _ hx Y hY
      change matAd ((r : ℂ) • x) Y ∈ gAlg
      rw [cos_matAd_smul_left]
      exact gAlg.smul_mem r (hx Y hY)
  have hexpand : ∀ X ∈ gAlg, X = ∑ a : Fin d, (frobInner (T a) X : ℂ) • T a := by
    intro X hX
    refine Submodule.span_induction
      (p := fun Y _ => Y = ∑ a : Fin d, (frobInner (T a) Y : ℂ) • T a) ?_ ?_ ?_ ?_ hX
    · rintro _ ⟨b, rfl⟩
      rw [Finset.sum_eq_single b]
      · rw [horth b b]; simp
      · intro a _ hab; rw [horth a b]; simp [hab]
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    · simp [cos_frobInner_zero_right]
    · intro x y _ _ hx hy
      conv_lhs => rw [hx, hy]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [cos_frobInner_add_right, Complex.ofReal_add, add_smul]
    · intro r x _ hx
      have hrx : r • x = (r : ℂ) • x := rfl
      rw [hrx]
      conv_lhs => rw [hx]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [cos_frobInner_smul_right, Complex.ofReal_mul, mul_smul]
  -- Define Casimir operator on matrices: C(X) = -∑_a ad_{T_a}(ad_{T_a}(X))
  let Cmat : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ :=
    fun X => -(∑ a : Fin d, matAd (T a) (matAd (T a) X))
  have hCmat_mem : ∀ X ∈ gAlg, Cmat X ∈ gAlg := by
    intro X hX
    refine gAlg.neg_mem (gAlg.sum_mem fun a _ => hclosed_g (T a) (hmem_T a) _ (hclosed_g (T a) (hmem_T a) X hX))
  have hCmat_inner : ∀ X Y : Matrix (Fin N) (Fin N) ℂ,
      frobInner X (Cmat Y) = ∑ a : Fin d, frobInner (matAd (T a) X) (matAd (T a) Y) := by
    intro X Y
    dsimp only [Cmat]
    rw [cos_frobInner_neg_right, cos_frobInner_sum_right, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [cos_frobInner_matAd_skew X (T a) (matAd (T a) Y) (hskew a), neg_neg]
  have hCmat_comm : ∀ W ∈ gAlg, ∀ X : Matrix (Fin N) (Fin N) ℂ,
      matAd W (Cmat X) = Cmat (matAd W X) := by
    intro W hW X
    dsimp only [Cmat]
    have hneg_ad : matAd W (-(∑ a : Fin d, matAd (T a) (matAd (T a) X))) =
        -(∑ a : Fin d, matAd W (matAd (T a) (matAd (T a) X))) := by
      have h1 : ∀ A B : Matrix (Fin N) (Fin N) ℂ, matAd A (-B) = -matAd A B := by
        intro A B; unfold matAd; rw [Matrix.mul_neg, Matrix.neg_mul]; abel
      rw [h1, cos_matAd_sum_right]
    rw [hneg_ad]
    congr 1
    have hdiff :
        (∑ a : Fin d, matAd W (matAd (T a) (matAd (T a) X))) -
          (∑ a : Fin d, matAd (T a) (matAd (T a) (matAd W X))) = 0 := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ a : Fin d,
          matAd W (matAd (T a) (matAd (T a) X)) - matAd (T a) (matAd (T a) (matAd W X)) =
            matAd (matAd W (T a)) (matAd (T a) X) + matAd (T a) (matAd (matAd W (T a)) X) := by
        intro a
        rw [cos_matAd_jacobi W (T a) (matAd (T a) X), cos_matAd_jacobi W (T a) X, cos_matAd_add_right]
        abel
      simp_rw [hterm]
      let α : Fin d → Fin d → ℝ := fun a c => frobInner (T c) (matAd W (T a))
      have hα_anti : ∀ a c, α c a = -α a c := by
        intro a c
        dsimp only [α]
        rw [cos_frobInner_matAd_skew (T a) W (T c) (hskew_g W hW), cos_frobInner_comm]
      have hexp_ad : ∀ a : Fin d,
          matAd W (T a) = ∑ c : Fin d, (α a c : ℂ) • T c :=
        fun a => hexpand _ (hclosed_g W hW (T a) (hmem_T a))
      have hrew : ∀ a : Fin d,
          matAd (matAd W (T a)) (matAd (T a) X) + matAd (T a) (matAd (matAd W (T a)) X) =
            (∑ c : Fin d, (α a c : ℂ) • matAd (T c) (matAd (T a) X)) +
            (∑ c : Fin d, (α a c : ℂ) • matAd (T a) (matAd (T c) X)) := by
        intro a
        rw [hexp_ad a, cos_matAd_sum_left, cos_matAd_sum_left, cos_matAd_sum_right]
        congr 1
        · refine Finset.sum_congr rfl fun c _ => cos_matAd_smul_left (α a c) (T c) (matAd (T a) X)
        · refine Finset.sum_congr rfl fun c _ => by
            rw [cos_matAd_smul_left, cos_matAd_smul_right]
      simp_rw [hrew]
      rw [Finset.sum_add_distrib]
      have hswap :
          (∑ a : Fin d, ∑ c : Fin d, (α a c : ℂ) • matAd (T a) (matAd (T c) X)) =
          -(∑ a : Fin d, ∑ c : Fin d, (α a c : ℂ) • matAd (T c) (matAd (T a) X)) := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hα_anti a c, Complex.ofReal_neg, neg_smul]
      rw [hswap, add_neg_cancel]
    exact sub_eq_zero.mp hdiff
  -- Coordinate space E = EuclideanSpace ℝ (Fin d)
  let E := EuclideanSpace ℝ (Fin d)
  let φ : E → Matrix (Fin N) (Fin N) ℂ :=
    fun v => ∑ a : Fin d, (v a : ℂ) • T a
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
  have hφ_coord : ∀ (v : E) (b : Fin d), frobInner (T b) (φ v) = v b := by
    intro v b
    dsimp only [φ]
    rw [cos_frobInner_sum_right, Finset.sum_eq_single b]
    · rw [cos_frobInner_smul_right, horth b b]; simp
    · intro a _ hab; rw [cos_frobInner_smul_right, horth b a]; simp [hab.symm]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  -- Linear operator C_E on E representing Cmat in the basis T
  let C_E : E →ₗ[ℝ] E :=
    { toFun := fun v => WithLp.toLp 2 (fun b : Fin d => frobInner (T b) (Cmat (φ v)))
      map_add' := by
        intro u v
        ext b
        have h1 : frobInner (T b) (Cmat (φ (u + v))) =
            frobInner (T b) (Cmat (φ u)) + frobInner (T b) (Cmat (φ v)) := by
          rw [hCmat_inner (T b) (φ (u + v)), hCmat_inner (T b) (φ u), hCmat_inner (T b) (φ v),
            hφ_add]
          calc ∑ a : Fin d, frobInner (matAd (T a) (T b)) (matAd (T a) (φ u + φ v))
              = ∑ a : Fin d,
                  (frobInner (matAd (T a) (T b)) (matAd (T a) (φ u)) +
                   frobInner (matAd (T a) (T b)) (matAd (T a) (φ v))) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [cos_matAd_add_right, cos_frobInner_add_right]
            _ = (∑ a : Fin d, frobInner (matAd (T a) (T b)) (matAd (T a) (φ u))) +
                (∑ a : Fin d, frobInner (matAd (T a) (T b)) (matAd (T a) (φ v))) :=
                Finset.sum_add_distrib
        exact h1
      map_smul' := by
        intro r v
        ext b
        have h1 : frobInner (T b) (Cmat (φ (r • v))) = r * frobInner (T b) (Cmat (φ v)) := by
          rw [hφ_smul, hCmat_inner, hCmat_inner, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [cos_matAd_smul_right, cos_frobInner_smul_right]
        exact h1 }
  have hC_symm : C_E.IsSymmetric := by
    intro u v
    have h1 : ∀ x y : E,
        ∑ b : Fin d, x.ofLp b * frobInner (T b) (Cmat (φ y)) =
          ∑ a : Fin d, frobInner (matAd (T a) (φ x)) (matAd (T a) (φ y)) := by
      intro x y
      calc ∑ b : Fin d, x.ofLp b * frobInner (T b) (Cmat (φ y))
          = ∑ b : Fin d, frobInner ((x.ofLp b : ℂ) • T b) (Cmat (φ y)) := by
            refine Finset.sum_congr rfl fun b _ => (cos_frobInner_smul_left _ _ _).symm
        _ = frobInner (φ x) (Cmat (φ y)) := (cos_frobInner_sum_left _ _ _).symm
        _ = ∑ a : Fin d, frobInner (matAd (T a) (φ x)) (matAd (T a) (φ y)) :=
            hCmat_inner (φ x) (φ y)
    have hL : inner ℝ (C_E u) v = ∑ b : Fin d, v.ofLp b * frobInner (T b) (Cmat (φ u)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, C_E, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
    have hR : inner ℝ u (C_E v) = ∑ b : Fin d, u.ofLp b * frobInner (T b) (Cmat (φ v)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, C_E, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
      refine Finset.sum_congr rfl fun b _ => mul_comm _ _
    rw [hL, hR, h1 v u, h1 u v]
    refine Finset.sum_congr rfl fun a _ => cos_frobInner_comm _ _
  -- Extract a real eigenvalue λ and nonzero eigenvector v₀ of C_E
  have hfin : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  let eigBasis := hC_symm.eigenvectorBasis hfin
  let i0 : Fin d := ⟨0, hd⟩
  let v₀ : E := eigBasis i0
  let lam : ℝ := hC_symm.eigenvalues hfin i0
  have hv₀_ne : v₀ ≠ 0 := eigBasis.orthonormal.ne_zero i0
  have hv₀_eig : C_E v₀ = lam • v₀ := hC_symm.apply_eigenvectorBasis hfin i0
  have hφv₀_ne : φ v₀ ≠ 0 := by
    intro hzero
    apply hv₀_ne
    ext b
    have := hφ_coord v₀ b
    rw [hzero, cos_frobInner_zero_right] at this
    exact this.symm
  have hφv₀_eig : Cmat (φ v₀) = (lam : ℂ) • φ v₀ := by
    have h1 := hexpand (Cmat (φ v₀)) (hCmat_mem (φ v₀) (hφ_mem v₀))
    have h2 := hexpand ((lam : ℂ) • φ v₀) (gAlg.smul_mem lam (hφ_mem v₀))
    rw [h1, h2]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hcb : (C_E v₀) b = (lam • v₀) b := congrArg (fun x : E => x b) hv₀_eig
    have hleft : frobInner (T b) (Cmat (φ v₀)) = (C_E v₀) b := rfl
    have hright : frobInner (T b) ((lam : ℂ) • φ v₀) = (lam • v₀) b := by
      rw [cos_frobInner_smul_right, hφ_coord v₀ b]
      rfl
    rw [hleft, hright, hcb]
  -- Show the eigenspace I_lam = {X ∈ gAlg | Cmat X = lam • X} is a nonzero ideal of gAlg
  let Ilam : Submodule ℝ (Matrix (Fin N) (Fin N) ℂ) :=
    { carrier := {X | X ∈ gAlg ∧ Cmat X = (lam : ℂ) • X}
      add_mem' := by
        rintro X Y ⟨hX, heX⟩ ⟨hY, heY⟩
        refine ⟨gAlg.add_mem hX hY, ?_⟩
        have hadd : Cmat (X + Y) = Cmat X + Cmat Y := by
          dsimp only [Cmat]
          simp_rw [cos_matAd_add_right]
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
          simp_rw [cos_matAd_smul_right]
          rw [← Finset.smul_sum, smul_neg]
        rw [hsm, heX, smul_comm] }
  have hIlam_le : Ilam ≤ gAlg := fun _ h => h.1
  have hIlam_ideal : ∀ W ∈ gAlg, ∀ X ∈ Ilam, matAd W X ∈ Ilam := by
    intro W hW X hX
    refine ⟨hclosed_g W hW X hX.1, ?_⟩
    rw [← hCmat_comm W hW X, hX.2, cos_matAd_smul_right]
  have hIlam_ne_bot : Ilam ≠ ⊥ := by
    intro hbot
    have hmem : φ v₀ ∈ Ilam := ⟨hφ_mem v₀, hφv₀_eig⟩
    rw [hbot] at hmem
    exact hφv₀_ne hmem
  have hIlam_top : Ilam = gAlg := by
    rcases hsimple Ilam hIlam_le hIlam_ideal with hbot | htop
    · exact (hIlam_ne_bot hbot).elim
    · exact htop
  have hCmat_all : ∀ X ∈ gAlg, Cmat X = (lam : ℂ) • X := by
    intro X hX
    rw [← hIlam_top] at hX
    exact hX.2
  refine ⟨lam, fun b => ?_⟩
  have h1 := hCmat_inner (T b) (T b)
  rw [hCmat_all (T b) (hmem_T b), cos_frobInner_smul_right, horth b b] at h1
  simp only [↓reduceIte, mul_one] at h1
  exact h1.symm

/-- The Casimir constant of a simple Lie algebra from its total (TeX lines 88 and 89): if
`∑_b ∑_a ‖[T_a, T_b]‖² = d * c` for an orthonormal basis `T` of `d` elements, then
`∑_a ‖[T_a, T_b]‖² = c` for every `b`. -/
public theorem casimir_const_of_total {N d : ℕ} (T : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hsimple : ∀ I : Submodule ℝ (Matrix (Fin N) (Fin N) ℂ),
      I ≤ Submodule.span ℝ (Set.range T) →
      (∀ X ∈ Submodule.span ℝ (Set.range T), ∀ Y ∈ I, matAd X Y ∈ I) →
      I = ⊥ ∨ I = Submodule.span ℝ (Set.range T))
    {c : ℝ} (htot : ∑ b : Fin d, ∑ a : Fin d, frobNormSq (matAd (T a) (T b)) = (d : ℝ) * c) :
    ∀ b, ∑ a : Fin d, frobNormSq (matAd (T a) (T b)) = c := by
  intro b
  have hd : 0 < d := b.pos
  obtain ⟨lam, hlam⟩ := cos_casimir_scalar T hskew horth hclosed hsimple hd
  have hsum : (d : ℝ) * lam = (d : ℝ) * c := by
    rw [← htot, Finset.sum_congr rfl fun bb _ => hlam bb]
    simp
  rw [hlam b]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd.ne') hsum

/-- The converse: if `∑_a ‖[T_a, T_b]‖² = c` for every `b`, then the sum over all `d` values of `b`
is `d * c`. -/
public theorem casimir_total_of_const {N d : ℕ} (T : Fin d → Matrix (Fin N) (Fin N) ℂ)
    {c : ℝ} (hconst : ∀ b, ∑ a : Fin d, frobNormSq (matAd (T a) (T b)) = c) :
    ∑ b : Fin d, ∑ a : Fin d, frobNormSq (matAd (T a) (T b)) = (d : ℝ) * c := by
  simp [hconst]

end PCMMassGap
