-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SimpleModelBasis
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.Hilbert
public import PCMMassGap.Defs.ExternalInputs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Model Application 3: Effective Types & Even-Square Subsequential Limits (§1, §5)

Proof of `model_rpstate_and_effective_types_application_proof` for every eligible simple
non-Abelian compact Lie group model `M : PCMGroupRep`, given the compact-group tensor-power
theorem in `GeneralCompactGroupFacts` (Part B, even-square `RPState` existence and universal
subsequential-limit inclusion, is unconditional from the eligible lattice setup; Part A,
`EffectiveTypesExternalInputs M`, uses `G_grp.brauer_burnside_compact M`):
- **Part A (`EffectiveTypesExternalInputs M`):** Constructs a nontrivial left-acting
  irreducible unitary representation `πL : EffectiveIrrep M` from the adjoint representation
  on `span ℝ (range T)` (via `EuclideanSpace ℂ (Fin M.dim)` + orthogonal decomposition
  strong induction on `Module.finrank ℂ`), paired with `G_grp.brauer_burnside_compact M`.
- **Part B (Even-square subsequential limits & `RPState M β`):** Establishes existence of
  even-square subsequential local limits via Prokhorov compactness of
  `ProbabilityMeasure (LatticeConfig M.G)`, and proves that every even-square subsequential
  local limit satisfies `IsProbabilityMeasure`, `IsTranslationInvariant`, `siteReflectInv`,
  `siteRP`, `bondRP`, and `IsGibbsState`.
-/

public section

namespace PCMMassGap.Proofs

open scoped BigOperators Matrix ComplexConjugate Matrix.Norms.Operator
open MeasureTheory

/-! ### Part A: `EffectiveTypesExternalInputs M` via the left adjoint representation -/

private lemma rho_conjTranspose_eq_inv (M : PCMGroupRep) (g : M.G) :
    (M.ρ g)ᴴ = M.ρ g⁻¹ := by
  have h1 : (M.ρ g)ᴴ * M.ρ g = 1 := M.ρ_unitary g
  have h2 : M.ρ g * M.ρ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  calc (M.ρ g)ᴴ = (M.ρ g)ᴴ * 1 := (Matrix.mul_one _).symm
    _ = (M.ρ g)ᴴ * (M.ρ g * M.ρ g⁻¹) := by rw [h2]
    _ = ((M.ρ g)ᴴ * M.ρ g) * M.ρ g⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * M.ρ g⁻¹ := by rw [h1]
    _ = M.ρ g⁻¹ := Matrix.one_mul _

private lemma rho_mul_conjTranspose (M : PCMGroupRep) (g : M.G) :
    M.ρ g * (M.ρ g)ᴴ = 1 := by
  rw [rho_conjTranspose_eq_inv, ← map_mul, mul_inv_cancel, map_one]

private lemma frobInner_add_right {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  simp [frobInner, Matrix.mul_add, Matrix.trace_add]

private lemma frobInner_smul_real_right {N : ℕ} (r : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A ((r : ℂ) • B) = r * frobInner A B := by
  simp [frobInner, Matrix.trace_smul]

private lemma frobInner_sum_right {N : ℕ} {ι : Type*} (s : Finset ι)
    (A : Matrix (Fin N) (Fin N) ℂ) (f : ι → Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (∑ i ∈ s, f i) = ∑ i ∈ s, frobInner A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobInner]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, frobInner_add_right, ih, Finset.sum_insert hi]

private lemma frobInner_conj_unitary (M : PCMGroupRep) (g : M.G)
    (A B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    frobInner (M.ρ g * A * (M.ρ g)ᴴ) (M.ρ g * B * (M.ρ g)ᴴ) = frobInner A B := by
  unfold frobInner
  have h1 : (M.ρ g * A * (M.ρ g)ᴴ)ᴴ = M.ρ g * Aᴴ * (M.ρ g)ᴴ := by
    simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [h1]
  have h2 : (M.ρ g * Aᴴ * (M.ρ g)ᴴ) * (M.ρ g * B * (M.ρ g)ᴴ) =
      M.ρ g * (Aᴴ * B) * (M.ρ g)ᴴ := by
    calc (M.ρ g * Aᴴ * (M.ρ g)ᴴ) * (M.ρ g * B * (M.ρ g)ᴴ)
        = M.ρ g * Aᴴ * ((M.ρ g)ᴴ * M.ρ g) * B * (M.ρ g)ᴴ := by simp [Matrix.mul_assoc]
      _ = M.ρ g * Aᴴ * 1 * B * (M.ρ g)ᴴ := by rw [M.ρ_unitary g]
      _ = M.ρ g * (Aᴴ * B) * (M.ρ g)ᴴ := by simp [Matrix.mul_assoc]
  rw [h2, Matrix.trace_mul_cycle, M.ρ_unitary g, Matrix.one_mul]

private lemma matrix_real_smul {N : ℕ} (r : ℝ) (X : Matrix (Fin N) (Fin N) ℂ) :
    r • X = (r : ℂ) • X := by
  ext i j
  simp [Complex.real_smul]

private lemma mem_span_orthonormal_eq {N d : ℕ}
    (T : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (hT_ortho : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    {X : Matrix (Fin N) (Fin N) ℂ} (hX : X ∈ Submodule.span ℝ (Set.range T)) :
    X = ∑ b : Fin d, (frobInner (T b) X : ℂ) • T b := by
  have hgen : ∀ Y ∈ Submodule.span ℝ (Set.range T),
      Y = ∑ b : Fin d, (frobInner (T b) Y : ℂ) • T b := by
    intro Y hY
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
    · rintro _ ⟨a, rfl⟩
      rw [Finset.sum_eq_single a]
      · rw [hT_ortho a a]; simp
      · intro b _ hba; rw [hT_ortho b a]; simp [hba]
      · intro h; exact (h (Finset.mem_univ a)).elim
    · simp [frobInner]
    · intro x y _ _ hx hy
      conv_lhs => rw [hx, hy]
      rw [← Finset.sum_add_distrib]
      congr 1; ext b
      rw [frobInner_add_right, Complex.ofReal_add, add_smul]
    · intro r x _ hx
      conv_lhs => rw [hx]
      have hr : r • (∑ b : Fin d, (frobInner (T b) x : ℂ) • T b) =
          ∑ b : Fin d, (r * frobInner (T b) x : ℂ) • T b := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [matrix_real_smul, smul_smul]
      rw [hr]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [matrix_real_smul, frobInner_smul_real_right, Complex.ofReal_mul]
  exact hgen X hX

private lemma hasDerivAt_exp_complex_smul {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp ((t : ℂ) • X)) X 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h
  have hfun : (fun t : ℝ => NormedSpace.exp (t • X)) =
      (fun t : ℝ => NormedSpace.exp ((t : ℂ) • X)) := by
    funext t
    rw [matrix_real_smul]
  rw [← hfun]
  exact h

private lemma exp_conj_rho (M : PCMGroupRep) (g : M.G)
    (X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    NormedSpace.exp (M.ρ g * X * (M.ρ g)ᴴ) = M.ρ g * NormedSpace.exp X * (M.ρ g)ᴴ := by
  let u : (Matrix (Fin M.repDim) (Fin M.repDim) ℂ)ˣ :=
    { val := M.ρ g
      inv := (M.ρ g)ᴴ
      val_inv := rho_mul_conjTranspose M g
      inv_val := M.ρ_unitary g }
  exact Matrix.exp_units_conj u X

private lemma exists_left_nontrivial_irrep (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M) :
    ∃ πL : EffectiveIrrep M, πL.IsNontrivial ∧
      ∀ (h : M.G) (v : πL.V), πL.rep (QuotientGroup.mk (1, h)) v = v := by
  rcases hM.has_orthonormal_lie_basis with
    ⟨T, hT_skew, hT_ortho, hT_exp, hT_span, _hT_ad, _hT_simple, hT_casimir⟩
  -- Adjoint conjugation preserves the real Lie algebra span ℝ (range T)
  have hAd_mem : ∀ (g : M.G) (a : Fin M.dim),
      M.ρ g * T a * (M.ρ g)ᴴ ∈ Submodule.span ℝ (Set.range T) := by
    intro g a
    apply hT_span
    · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hT_skew a,
        Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    · intro t
      rcases hT_exp a t with ⟨h, hh⟩
      refine ⟨g * h * g⁻¹, ?_⟩
      rw [map_mul, map_mul, ← rho_conjTranspose_eq_inv, hh, ← exp_conj_rho]
      congr 1
      ext i j
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul,
        Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  -- Real orthogonal matrix entries A g b a = frobInner (T b) (ρ(g) T_a ρ(g)ᴴ)
  let A : M.G → Matrix (Fin M.dim) (Fin M.dim) ℝ :=
    fun g b a => frobInner (T b) (M.ρ g * T a * (M.ρ g)ᴴ)
  have hAd_eq : ∀ (g : M.G) (a : Fin M.dim),
      M.ρ g * T a * (M.ρ g)ᴴ = ∑ b : Fin M.dim, (A g b a : ℂ) • T b :=
    fun g a => mem_span_orthonormal_eq T hT_ortho (hAd_mem g a)
  have hA_one : A 1 = 1 := by
    ext b a
    simp only [A, map_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
      hT_ortho b a, Matrix.one_apply]
  have hA_mul : ∀ g₁ g₂ : M.G, A (g₁ * g₂) = A g₁ * A g₂ := by
    intro g₁ g₂
    ext b a
    rw [Matrix.mul_apply]
    simp only [A]
    have hconj : M.ρ (g₁ * g₂) * T a * (M.ρ (g₁ * g₂))ᴴ =
        M.ρ g₁ * (M.ρ g₂ * T a * (M.ρ g₂)ᴴ) * (M.ρ g₁)ᴴ := by
      simp [map_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hconj, hAd_eq g₂ a, Matrix.mul_sum, Matrix.sum_mul, frobInner_sum_right]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, frobInner_smul_real_right, mul_comm, ← hAd_eq g₂ a]
  have hA_orth : ∀ g : M.G, (A g)ᵀ * A g = 1 := by
    intro g
    ext a c
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 := frobInner_conj_unitary M g (T a) (T c)
    rw [hT_ortho a c] at h1
    rw [← h1]
    conv_lhs =>
      arg 2; ext b
      rw [Matrix.transpose_apply]
    rw [hAd_eq g a, hAd_eq g c]
    have hsum : frobInner (∑ b : Fin M.dim, (A g b a : ℂ) • T b)
        (∑ d : Fin M.dim, (A g d c : ℂ) • T d) =
        ∑ b : Fin M.dim, A g b a * A g b c := by
      unfold frobInner
      rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      congr 1; ext b
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      rw [Finset.sum_eq_single b]
      · have hsmul : ((A g b a : ℂ) • T b)ᴴ * ((A g b c : ℂ) • T b) =
            (((A g b a * A g b c : ℝ) : ℂ)) • ((T b)ᴴ * T b) := by
          ext i j
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
            smul_eq_mul, Finset.mul_sum, Complex.star_def, Complex.ofReal_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul, Complex.conj_ofReal]; ring
        rw [hsmul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        have hbb : (((T b)ᴴ * T b).trace).re = 1 := by
          have := hT_ortho b b; simpa [frobInner] using this
        rw [hbb, mul_one]
      · intro d _ hdb
        have hsmul : ((A g b a : ℂ) • T b)ᴴ * ((A g d c : ℂ) • T d) =
            (((A g b a * A g d c : ℝ) : ℂ)) • ((T b)ᴴ * T d) := by
          ext i j
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
            smul_eq_mul, Finset.mul_sum, Complex.star_def, Complex.ofReal_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul, Complex.conj_ofReal]; ring
        rw [hsmul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        have hbd : (((T b)ᴴ * T d).trace).re = 0 := by
          have := hT_ortho b d; simpa [frobInner, hdb.symm] using this
        rw [hbd, mul_zero]
      · intro h; exact (h (Finset.mem_univ b)).elim
    exact hsum.symm
  have hA_cont : ∀ b a : Fin M.dim, Continuous (fun g : M.G => A g b a) := by
    intro b a
    have hmat : Continuous (fun g : M.G => (T b)ᴴ * (M.ρ g * T a * (M.ρ g)ᴴ)) := by
      have hct : Continuous (fun g : M.G => (M.ρ g)ᴴ) :=
        continuous_pi fun i => continuous_pi fun j =>
          continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp M.ρ_continuous))
      exact continuous_const.matrix_mul ((M.ρ_continuous.matrix_mul continuous_const).matrix_mul hct)
    exact Complex.continuous_re.comp hmat.matrix_trace
  -- Triviality of A on the center Z(G)
  have hA_center : ∀ z ∈ Subgroup.center M.G, A z = 1 := by
    intro z hz
    have hfix : ∀ a : Fin M.dim, M.ρ z * T a * (M.ρ z)ᴴ = T a := by
      intro a
      have hexp_eq : (fun t : ℝ => NormedSpace.exp ((t : ℂ) • (M.ρ z * T a * (M.ρ z)ᴴ))) =
          (fun t : ℝ => NormedSpace.exp ((t : ℂ) • T a)) := by
        funext t
        rcases hT_exp a t with ⟨h, hh⟩
        have hsmul : (t : ℂ) • (M.ρ z * T a * (M.ρ z)ᴴ) =
            M.ρ z * ((t : ℂ) • T a) * (M.ρ z)ᴴ := by
          ext i j
          simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
            Finset.sum_mul, Matrix.conjTranspose_apply]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
        rw [hsmul, exp_conj_rho, ← hh, rho_conjTranspose_eq_inv, ← map_mul, ← map_mul]
        have hcomm := Subgroup.mem_center_iff.mp hz h
        have hzh : z * h * z⁻¹ = h := by rw [← hcomm, mul_assoc, mul_inv_cancel, mul_one]
        rw [hzh]
      have hd1 := hasDerivAt_exp_complex_smul (M.ρ z * T a * (M.ρ z)ᴴ)
      have hd2 := hasDerivAt_exp_complex_smul (T a)
      rw [hexp_eq] at hd1
      exact hd1.unique hd2
    ext b a
    simp only [A, hfix a, hT_ortho b a, Matrix.one_apply]
  -- Nontriviality of A: if A g = 1 for all g, then matAd (T a) (T b) = 0, contradicting cG > 0
  have hA_nontriv : ∃ g : M.G, A g ≠ 1 := by
    by_contra hall
    push Not at hall
    have hfix : ∀ (g : M.G) (b : Fin M.dim), M.ρ g * T b * (M.ρ g)ᴴ = T b := by
      intro g b
      rw [hAd_eq g b, hall g]
      rw [Finset.sum_eq_single b]
      · simp
      · intro c _ hcb; simp [hcb]
      · intro h; exact (h (Finset.mem_univ b)).elim
    have hcomm_zero : ∀ a b : Fin M.dim, matAd (T a) (T b) = 0 := by
      intro a b
      have hconst : (fun t : ℝ =>
          NormedSpace.exp ((t : ℂ) • T a) * T b * NormedSpace.exp (((-t : ℝ) : ℂ) • T a)) =
          fun _ : ℝ => T b := by
        funext t
        rcases hT_exp a t with ⟨g, hg⟩
        have hinv : (M.ρ g)ᴴ = NormedSpace.exp (((-t : ℝ) : ℂ) • T a) := by
          rw [hg, ← Matrix.exp_conjTranspose]
          congr 1
          ext i j
          have hsk := congrArg (fun X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => X i j) (hT_skew a)
          simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
            Matrix.neg_apply, Complex.star_def, Complex.ofReal_neg] at hsk ⊢
          rw [map_mul, Complex.conj_ofReal, hsk]; ring
        rw [← hg, ← hinv, hfix g b]
      have hdL : HasDerivAt (fun t : ℝ => NormedSpace.exp ((t : ℂ) • T a)) (T a) 0 :=
        hasDerivAt_exp_complex_smul (T a)
      have hdR : HasDerivAt (fun t : ℝ => NormedSpace.exp (((-t : ℝ) : ℂ) • T a)) (-T a) 0 := by
        have h1 := hasDerivAt_exp_complex_smul (-T a)
        have hfun : (fun t : ℝ => NormedSpace.exp ((t : ℂ) • (-T a))) =
            (fun t : ℝ => NormedSpace.exp (((-t : ℝ) : ℂ) • T a)) := by
          funext t; congr 1; simp [smul_neg, neg_smul]
        rwa [hfun] at h1
      have hdProd : HasDerivAt
          (fun t : ℝ => NormedSpace.exp ((t : ℂ) • T a) * T b *
            NormedSpace.exp (((-t : ℝ) : ℂ) • T a))
          (T a * T b * NormedSpace.exp (((-0 : ℝ) : ℂ) • T a) +
            NormedSpace.exp (((0 : ℝ) : ℂ) • T a) * T b * -T a) 0 :=
        (hdL.mul_const (T b)).mul hdR
      rw [hconst] at hdProd
      have hd0 : HasDerivAt (fun _ : ℝ => T b) 0 0 := hasDerivAt_const 0 (T b)
      have heq := hdProd.unique hd0
      simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one, neg_zero, Complex.ofReal_zero] at heq
      -- heq : T a * T b + T b * -T a = 0
      unfold matAd
      simpa [Matrix.mul_neg, sub_eq_add_neg] using heq
    let b0 : Fin M.dim := ⟨0, M.dim_pos⟩
    have hcG0 := hT_casimir b0
    simp only [hcomm_zero _ b0, frobNormSq, frobInner, Matrix.conjTranspose_zero,
      Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re, Finset.sum_const_zero] at hcG0
    linarith [M.cG_pos]
  -- Build unitary representation on V₀ := EuclideanSpace ℂ (Fin M.dim)
  let V₀ := EuclideanSpace ℂ (Fin M.dim)
  let matOp : M.G → (V₀ →ₗ[ℂ] V₀) := fun g =>
    { toFun := fun v => WithLp.toLp 2 (fun b : Fin M.dim => ∑ a : Fin M.dim, (A g b a : ℂ) * v.ofLp a)
      map_add' := fun x y => by
        ext b
        change ∑ a : Fin M.dim, (A g b a : ℂ) * (x.ofLp a + y.ofLp a) =
          (∑ a : Fin M.dim, (A g b a : ℂ) * x.ofLp a) +
          (∑ a : Fin M.dim, (A g b a : ℂ) * y.ofLp a)
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext b
        change ∑ a : Fin M.dim, (A g b a : ℂ) * (c * x.ofLp a) =
          c * ∑ a : Fin M.dim, (A g b a : ℂ) * x.ofLp a
        simp [Finset.mul_sum, mul_left_comm] }
  have matOp_isom : ∀ (g : M.G) (v : V₀), ‖matOp g v‖ = ‖v‖ := by
    intro g v
    have hsq : ‖matOp g v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [matOp, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
      have hinner : ∀ w : Fin M.dim → ℂ,
          ∑ b : Fin M.dim, ‖w b‖ ^ 2 = (∑ b : Fin M.dim, star (w b) * w b).re := by
        intro w
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hinner, hinner]
      congr 1
      calc ∑ b : Fin M.dim,
            star (∑ a : Fin M.dim, (A g b a : ℂ) * v.ofLp a) *
            (∑ c : Fin M.dim, (A g b c : ℂ) * v.ofLp c)
          = ∑ b : Fin M.dim, ∑ a : Fin M.dim, ∑ c : Fin M.dim,
              ((A g b a * A g b c : ℝ) : ℂ) * (star (v.ofLp a) * v.ofLp c) := by
            congr 1; ext b
            rw [star_sum, Finset.sum_mul]
            congr 1; ext a
            rw [Finset.mul_sum]
            congr 1; ext c
            simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
            ring
        _ = ∑ a : Fin M.dim, ∑ c : Fin M.dim,
              ((∑ b : Fin M.dim, A g b a * A g b c : ℝ) : ℂ) * (star (v.ofLp a) * v.ofLp c) := by
            rw [Finset.sum_comm]
            congr 1; ext a
            rw [Finset.sum_comm]
            congr 1; ext c
            rw [← Finset.sum_mul, Complex.ofReal_sum]
        _ = ∑ a : Fin M.dim, ∑ c : Fin M.dim,
              (if a = c then (1 : ℂ) else 0) * (star (v.ofLp a) * v.ofLp c) := by
            congr 1; ext a; congr 1; ext c
            have horth := congrArg (fun X : Matrix (Fin M.dim) (Fin M.dim) ℝ => X a c) (hA_orth g)
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at horth
            rw [horth]
            split_ifs <;> simp
        _ = ∑ a : Fin M.dim, star (v.ofLp a) * v.ofLp a := by
            congr 1; ext a
            rw [Finset.sum_eq_single a]
            · simp
            · intro c _ hca; simp [hca.symm]
            · intro h; exact (h (Finset.mem_univ a)).elim
    nlinarith [norm_nonneg (matOp g v), norm_nonneg v]
  let pairRep : M.G × M.G →* (V₀ →ₗᵢ[ℂ] V₀) :=
    { toFun := fun p => ⟨matOp p.1, matOp_isom p.1⟩
      map_one' := by
        ext v b
        change ∑ a : Fin M.dim, (A 1 b a : ℂ) * v.ofLp a = v.ofLp b
        rw [hA_one, Finset.sum_eq_single b]
        · simp
        · intro a _ hab; simp [hab.symm]
        · intro h; exact (h (Finset.mem_univ b)).elim
      map_mul' := fun p₁ p₂ => by
        ext v b
        change ∑ a : Fin M.dim, (A (p₁.1 * p₂.1) b a : ℂ) * v.ofLp a =
          ∑ c : Fin M.dim, (A p₁.1 b c : ℂ) * ∑ a : Fin M.dim, (A p₂.1 c a : ℂ) * v.ofLp a
        rw [hA_mul]
        calc ∑ a : Fin M.dim, ((∑ c : Fin M.dim, A p₁.1 b c * A p₂.1 c a : ℝ) : ℂ) * v.ofLp a
            = ∑ c : Fin M.dim, ∑ a : Fin M.dim,
                (A p₁.1 b c : ℂ) * ((A p₂.1 c a : ℂ) * v.ofLp a) := by
              simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
          _ = ∑ c : Fin M.dim, (A p₁.1 b c : ℂ) * ∑ a : Fin M.dim, (A p₂.1 c a : ℂ) * v.ofLp a := by
              refine Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm }
  let ρ₀ : EffectiveGroup M.G →* (V₀ →ₗᵢ[ℂ] V₀) :=
    QuotientGroup.lift (diagCenter M.G) pairRep (by
      rintro ⟨a, b⟩ ⟨hab, hz⟩
      dsimp only at hab hz
      ext v i
      change ∑ c : Fin M.dim, (A a i c : ℂ) * v.ofLp c = v.ofLp i
      rw [hA_center a hz, Finset.sum_eq_single i]
      · simp
      · intro c _ hci; simp [hci.symm]
      · intro h; exact (h (Finset.mem_univ i)).elim)
  have hρ₀_cont : ∀ v : V₀, Continuous (fun q : EffectiveGroup M.G => ρ₀ q v) := by
    intro v
    have hquot : Topology.IsQuotientMap (QuotientGroup.mk : M.G × M.G → EffectiveGroup M.G) :=
      isQuotientMap_quotient_mk'
    rw [hquot.continuous_iff]
    change Continuous (fun p : M.G × M.G => pairRep p v)
    have hcont_pi : Continuous (fun p : M.G × M.G =>
        fun b : Fin M.dim => ∑ a : Fin M.dim, (A p.1 b a : ℂ) * v.ofLp a) := by
      refine continuous_pi fun b => continuous_finsetSum Finset.univ fun a _ => ?_
      exact (Complex.continuous_ofReal.comp ((hA_cont b a).comp continuous_fst)).mul continuous_const
    exact (PiLp.continuous_toLp 2 (fun _ : Fin M.dim => ℂ)).comp hcont_pi
  have hρ₀_right : ∀ (h : M.G) (v : V₀), ρ₀ (QuotientGroup.mk (1, h)) v = v := by
    intro h v
    ext b
    change ∑ a : Fin M.dim, (A 1 b a : ℂ) * v.ofLp a = v.ofLp b
    rw [hA_one, Finset.sum_eq_single b]
    · simp
    · intro a _ hab; simp [hab.symm]
    · intro h; exact (h (Finset.mem_univ b)).elim
  have hρ₀_nontriv : ∃ (q : EffectiveGroup M.G) (v : V₀), ρ₀ q v ≠ v := by
    rcases hA_nontriv with ⟨g, hg⟩
    have hex : ∃ b a : Fin M.dim, A g b a ≠ (1 : Matrix (Fin M.dim) (Fin M.dim) ℝ) b a := by
      by_contra h
      push Not at h
      exact hg (Matrix.ext fun b a => h b a)
    rcases hex with ⟨b, a, hba⟩
    let ea : V₀ := WithLp.toLp 2 (fun c : Fin M.dim => if c = a then (1 : ℂ) else 0)
    refine ⟨QuotientGroup.mk (g, 1), ea, ?_⟩
    intro heq
    have hcomp := congrArg (fun x : V₀ => x.ofLp b) heq
    change (∑ c : Fin M.dim, (A g b c : ℂ) * (if c = a then (1 : ℂ) else 0)) =
      (if b = a then (1 : ℂ) else 0) at hcomp
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcomp
    have hre := congrArg Complex.re hcomp
    simp only [Complex.ofReal_re] at hre
    apply hba
    rw [Matrix.one_apply]
    split_ifs at hre ⊢ <;> simpa using hre
  -- Strong induction on Module.finrank ℂ W to extract a nontrivial irreducible subrepresentation
  have hExtract : ∀ n : ℕ, ∀ W : Submodule ℂ V₀,
      Module.finrank ℂ W ≤ n →
      (∀ q, ∀ w ∈ W, ρ₀ q w ∈ W) →
      (∃ q, ∃ w ∈ W, ρ₀ q w ≠ w) →
      ∃ πL : EffectiveIrrep M, πL.IsNontrivial ∧
        ∀ (h : M.G) (v : πL.V), πL.rep (QuotientGroup.mk (1, h)) v = v := by
    intro n
    induction n with
    | zero =>
      intro W hdim _ ⟨q, w, hw, hne⟩
      have h0 : Module.finrank ℂ W = 0 := Nat.eq_zero_of_le_zero hdim
      have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp h0
      rw [hWbot, Submodule.mem_bot] at hw
      subst hw
      exact (hne (map_zero (ρ₀ q))).elim
    | succ m ih =>
      intro W hdim hWinv hWnontriv
      by_cases hirr : ∀ U : Submodule ℂ V₀, U ≤ W → (∀ q, ∀ u ∈ U, ρ₀ q u ∈ U) → U = ⊥ ∨ U = W
      · -- W itself is irreducible
        have : Nontrivial ↥W := by
          rcases hWnontriv with ⟨q, w, hw, hne⟩
          refine ⟨⟨⟨w, hw⟩, 0, ?_⟩⟩
          intro h0
          have hw0 : w = 0 := congrArg Subtype.val h0
          subst hw0
          exact hne (map_zero (ρ₀ q))
        let repW : EffectiveGroup M.G →* (↥W →ₗᵢ[ℂ] ↥W) :=
          { toFun := fun q =>
              { toLinearMap := (ρ₀ q).toLinearMap.restrict (fun x hx => hWinv q x hx)
                norm_map' := fun x => (ρ₀ q).norm_map x.1 }
            map_one' := by ext x; simp
            map_mul' := fun q₁ q₂ => by
              ext x i
              change ((ρ₀ (q₁ * q₂)) x.1).ofLp i = ((ρ₀ q₁) ((ρ₀ q₂) x.1)).ofLp i
              rw [map_mul]; rfl }
        refine ⟨{
          V := ↥W
          nontrivialV := this
          rep := repW
          rep_continuous := fun v => continuous_induced_rng.mpr (by
            change Continuous (fun q : EffectiveGroup M.G => ρ₀ q v.1)
            exact hρ₀_cont v.1)
          irreducible := fun U hUinv => by
            let U' : Submodule ℂ V₀ := U.map W.subtype
            have hU'le : U' ≤ W := Submodule.map_subtype_le W U
            have hU'inv : ∀ q, ∀ u ∈ U', ρ₀ q u ∈ U' := by
              rintro q _ ⟨x, hx, rfl⟩
              exact ⟨repW q x, hUinv q x hx, rfl⟩
            rcases hirr U' hU'le hU'inv with hbot | htop
            · left
              rw [Submodule.eq_bot_iff]
              intro x hx
              have hx0 : (x : V₀) = 0 := by
                have hmem : (x : V₀) ∈ U' := ⟨x, hx, rfl⟩
                rw [hbot, Submodule.mem_bot] at hmem
                exact hmem
              exact Subtype.ext hx0
            · right
              rw [Submodule.eq_top_iff']
              intro x
              have hmem : (x : V₀) ∈ U' := by rw [htop]; exact x.2
              rcases hmem with ⟨y, hy, hyx⟩
              have hxy : y = x := Subtype.ext hyx
              rwa [← hxy]
        }, ?_, ?_⟩
        · rcases hWnontriv with ⟨q, w, hw, hne⟩
          refine ⟨q, ⟨w, hw⟩, ?_⟩
          intro h
          exact hne (congrArg Subtype.val h)
        · intro h v
          exact Subtype.ext (hρ₀_right h v.1)
      · push Not at hirr
        rcases hirr with ⟨U, hUle, hUinv, hUneBot, hUneW⟩
        let U' : Submodule ℂ V₀ := W ⊓ Uᗮ
        have hU'le : U' ≤ W := inf_le_left
        have hU'inv : ∀ q, ∀ u ∈ U', ρ₀ q u ∈ U' := by
          intro q u ⟨huW, huOrth⟩
          refine ⟨hWinv q u huW, ?_⟩
          change ρ₀ q u ∈ Uᗮ
          rw [Submodule.mem_orthogonal]
          intro x hxU
          have hinv : ρ₀ q⁻¹ x ∈ U := hUinv q⁻¹ x hxU
          have h0 : inner ℂ (ρ₀ q⁻¹ x) u = 0 := (Submodule.mem_orthogonal U u).mp huOrth _ hinv
          have hiso := (ρ₀ q).inner_map_map (ρ₀ q⁻¹ x) u
          have hqq : ρ₀ q (ρ₀ q⁻¹ x) = x := by
            change (ρ₀ q * ρ₀ q⁻¹) x = x
            rw [← map_mul, mul_inv_cancel, map_one]; rfl
          rw [hqq] at hiso
          rw [hiso, h0]
        have hUlt : U < W := lt_of_le_of_ne hUle hUneW
        have hU'lt : U' < W := by
          refine lt_of_le_of_ne hU'le ?_
          intro heq
          have hUleU' : U ≤ U' := by rw [heq]; exact hUle
          have hUleOrth : U ≤ Uᗮ := le_trans hUleU' inf_le_right
          apply hUneBot
          rw [Submodule.eq_bot_iff]
          intro x hx
          have h0 : inner ℂ x x = 0 := (Submodule.mem_orthogonal U x).mp (hUleOrth hx) x hx
          exact inner_self_eq_zero.mp h0
        have hdimU : Module.finrank ℂ U ≤ m := by
          have hlt := Submodule.finrank_lt_finrank_of_lt hUlt
          omega
        have hdimU' : Module.finrank ℂ U' ≤ m := by
          have hlt := Submodule.finrank_lt_finrank_of_lt hU'lt
          omega
        rcases hWnontriv with ⟨q, w, hwW, hne⟩
        have hsup : U ⊔ Uᗮ = ⊤ := U.isCompl_orthogonal.sup_eq_top
        have hw_mem : w ∈ U ⊔ Uᗮ := by rw [hsup]; trivial
        rcases Submodule.mem_sup.mp hw_mem with ⟨u, huU, u', hu'Orth, hsum⟩
        have hu'U' : u' ∈ U' := ⟨by
          have : u' = w - u := by rw [← hsum]; abel
          rw [this]
          exact W.sub_mem hwW (hUle huU), hu'Orth⟩
        by_cases hqu : ρ₀ q u ≠ u
        · exact ih U hdimU hUinv ⟨q, u, huU, hqu⟩
        · push Not at hqu
          have hqu' : ρ₀ q u' ≠ u' := by
            intro h
            apply hne
            rw [← hsum, map_add, hqu, h]
          exact ih U' hdimU' hU'inv ⟨q, u', hu'U', hqu'⟩
  exact hExtract (Module.finrank ℂ (⊤ : Submodule ℂ V₀)) ⊤ (le_refl _)
    (fun _ _ _ => trivial) (by
      rcases hρ₀_nontriv with ⟨q, v, hne⟩
      exact ⟨q, v, trivial, hne⟩)

/-- First part: Every eligible simple non-Abelian compact Lie group model `M` yields
`EffectiveTypesExternalInputs M` from `GeneralCompactGroupFacts`. -/
public theorem model_effective_types_application_proof (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M) (G_grp : GeneralCompactGroupFacts) :
    Nonempty (EffectiveTypesExternalInputs M) :=
  ⟨{ brauer_burnside_tensor_power := G_grp.brauer_burnside_compact M
     exists_left_nontrivial := exists_left_nontrivial_irrep M hM }⟩

/-! ### Part B (Blocks B1–B4): Compactness, weak convergence, symmetries, and `L^p` approximation -/

private lemma frobInner_comm {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A B = frobInner B A := by
  unfold frobInner
  have h1 : (Bᴴ * A) = (Aᴴ * B)ᴴ := by
    simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [h1, Matrix.trace_conjTranspose]
  change (star ((Aᴴ * B).trace)).re = ((Aᴴ * B).trace).re
  simp

private lemma frobNormSq_nonneg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ frobNormSq A := by
  unfold frobNormSq frobInner
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  change 0 ≤ ((Aᴴ * A) j j).re
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (A i j).re, sq_nonneg (A i j).im]

private lemma interaction_comm (M : PCMGroupRep) (u v : M.G) :
    M.interaction u v = M.interaction v u :=
  frobInner_comm (M.ρ u) (M.ρ v)

private lemma chordDist_symm (M : PCMGroupRep) (u v : M.G) :
    M.chordDist u v = M.chordDist v u := by
  unfold PCMGroupRep.chordDist frobNormSq frobInner
  congr 2
  have h : (M.ρ u - M.ρ v)ᴴ * (M.ρ u - M.ρ v) = (M.ρ v - M.ρ u)ᴴ * (M.ρ v - M.ρ u) := by
    have hneg : M.ρ u - M.ρ v = -(M.ρ v - M.ρ u) := by abel
    rw [hneg, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [h]

private lemma chordDist_sq_eq_interaction (M : PCMGroupRep) (u v : M.G) :
    M.chordDist u v ^ 2 = 2 * (M.repDim : ℝ) - 2 * M.interaction u v := by
  unfold PCMGroupRep.chordDist
  rw [Real.sq_sqrt (frobNormSq_nonneg _)]
  unfold frobNormSq frobInner PCMGroupRep.interaction
  have hexp : (M.ρ u - M.ρ v)ᴴ * (M.ρ u - M.ρ v) =
      (M.ρ u)ᴴ * M.ρ u + (M.ρ v)ᴴ * M.ρ v - (M.ρ u)ᴴ * M.ρ v - (M.ρ v)ᴴ * M.ρ u := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    abel
  rw [hexp, M.ρ_unitary u, M.ρ_unitary v]
  rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_one]
  simp only [Fintype.card_fin, Complex.sub_re, Complex.add_re, Complex.natCast_re]
  have hsym : (((M.ρ v)ᴴ * M.ρ u).trace).re = (((M.ρ u)ᴴ * M.ρ v).trace).re :=
    frobInner_comm (M.ρ v) (M.ρ u)
  rw [hsym]
  unfold frobInner
  ring

private lemma interaction_abs_le (M : PCMGroupRep) (u v : M.G) :
    |M.interaction u v| ≤ (M.repDim : ℝ) := by
  have h1 : 0 ≤ M.chordDist u v ^ 2 := sq_nonneg _
  rw [chordDist_sq_eq_interaction] at h1
  have h2 : 0 ≤ frobNormSq (M.ρ u + M.ρ v) := frobNormSq_nonneg _
  unfold frobNormSq frobInner at h2
  have hexp : (M.ρ u + M.ρ v)ᴴ * (M.ρ u + M.ρ v) =
      (M.ρ u)ᴴ * M.ρ u + (M.ρ v)ᴴ * M.ρ v + (M.ρ u)ᴴ * M.ρ v + (M.ρ v)ᴴ * M.ρ u := by
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    abel
  rw [hexp, M.ρ_unitary u, M.ρ_unitary v, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_add, Matrix.trace_one] at h2
  simp only [Fintype.card_fin, Complex.add_re, Complex.natCast_re] at h2
  have hsym : (((M.ρ v)ᴴ * M.ρ u).trace).re = M.interaction u v :=
    frobInner_comm (M.ρ v) (M.ρ u)
  have h2' : 0 ≤ (M.repDim : ℝ) + (M.repDim : ℝ) + M.interaction u v + M.interaction u v := by
    simpa [PCMGroupRep.interaction, frobInner, hsym] using h2
  rw [abs_le]
  constructor <;> linarith

private lemma continuous_interaction (M : PCMGroupRep) :
    Continuous (fun p : M.G × M.G => M.interaction p.1 p.2) := by
  have hct : Continuous (fun g : M.G => (M.ρ g)ᴴ) :=
    continuous_pi fun i => continuous_pi fun j =>
      continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp M.ρ_continuous))
  have hmul : Continuous (fun p : M.G × M.G => (M.ρ p.1)ᴴ * M.ρ p.2) :=
    (hct.comp continuous_fst).matrix_mul (M.ρ_continuous.comp continuous_snd)
  exact Complex.continuous_re.comp hmul.matrix_trace

private lemma continuous_chordDist (M : PCMGroupRep) :
    Continuous (fun p : M.G × M.G => M.chordDist p.1 p.2) := by
  have hsq : Continuous (fun p : M.G × M.G => 2 * (M.repDim : ℝ) - 2 * M.interaction p.1 p.2) :=
    continuous_const.sub (continuous_const.mul (continuous_interaction M))
  have heq : (fun p : M.G × M.G => M.chordDist p.1 p.2) =
      fun p => Real.sqrt (2 * (M.repDim : ℝ) - 2 * M.interaction p.1 p.2) := by
    funext p
    have hnn : 0 ≤ M.chordDist p.1 p.2 := Real.sqrt_nonneg _
    rw [← chordDist_sq_eq_interaction, Real.sqrt_sq hnn]
  rw [heq]
  exact Real.continuous_sqrt.comp hsq

private lemma continuous_torusBoltzmannWeight (M : PCMGroupRep) (m : ℕ) [NeZero m] (β : ℝ) :
    Continuous (torusBoltzmannWeight M m β) := by
  have hterm : ∀ x s : TorusSite m,
      Continuous (fun V : TorusConfig M m => M.chordDist (V x) (V (x + s)) ^ 2) := by
    intro x s
    have hp : Continuous (fun V : TorusConfig M m => (V x, V (x + s))) :=
      (continuous_apply x).prodMk (continuous_apply (x + s))
    exact ((continuous_chordDist M).comp hp).pow 2
  have hE : Continuous (torusSqChordEnergy M (m := m)) := by
    change Continuous (fun V : TorusConfig M m =>
      ∑ x ∈ (Finset.univ : Finset (TorusSite m)),
        (M.chordDist (V x) (V (x + stepX m)) ^ 2 + M.chordDist (V x) (V (x + stepY m)) ^ 2))
    exact continuous_finsetSum Finset.univ fun x _ => (hterm x (stepX m)).add (hterm x (stepY m))
  exact Real.continuous_exp.comp (continuous_const.mul hE)

private lemma torusBoltzmannWeight_bounds (M : PCMGroupRep) (m : ℕ) [NeZero m] {β : ℝ}
    (hβ : 0 ≤ β) (V : TorusConfig M m) :
    Real.exp (-4 * β * (M.repDim : ℝ) * (Fintype.card (TorusSite m) : ℝ)) ≤
      torusBoltzmannWeight M m β V ∧
    torusBoltzmannWeight M m β V ≤ 1 := by
  have hE_nonneg : 0 ≤ torusSqChordEnergy M V :=
    Finset.sum_nonneg fun x _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hE_upper : torusSqChordEnergy M V ≤ 8 * (M.repDim : ℝ) * (Fintype.card (TorusSite m) : ℝ) := by
    unfold torusSqChordEnergy torusEdgeChord
    calc ∑ x : TorusSite m, (M.chordDist (V x) (V (x + stepX m)) ^ 2 +
            M.chordDist (V x) (V (x + stepY m)) ^ 2)
        ≤ ∑ _x : TorusSite m, (4 * (M.repDim : ℝ) + 4 * (M.repDim : ℝ)) := by
          refine Finset.sum_le_sum fun x _ => add_le_add ?_ ?_
          · rw [chordDist_sq_eq_interaction]
            have h := (abs_le.mp (interaction_abs_le M (V x) (V (x + stepX m)))).1
            linarith
          · rw [chordDist_sq_eq_interaction]
            have h := (abs_le.mp (interaction_abs_le M (V x) (V (x + stepY m)))).1
            linarith
      _ = 8 * (M.repDim : ℝ) * (Fintype.card (TorusSite m) : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  constructor
  · unfold torusBoltzmannWeight
    exact Real.exp_le_exp.mpr (by nlinarith)
  · unfold torusBoltzmannWeight
    exact Real.exp_le_one_iff.mpr (by nlinarith)

private lemma torusZ_pos_local (M : PCMGroupRep) (m : ℕ) [NeZero m] {β : ℝ} (hβ : 0 ≤ β) :
    0 < torusZ M m β := by
  unfold torusZ
  set c : ℝ := Real.exp (-4 * β * (M.repDim : ℝ) * (Fintype.card (TorusSite m) : ℝ))
  have hc_pos : 0 < c := Real.exp_pos _
  have hint : Integrable (torusBoltzmannWeight M m β) (M.productHaar (TorusSite m)) :=
    (continuous_torusBoltzmannWeight M m β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle : ∫ _V : TorusConfig M m, c ∂(M.productHaar (TorusSite m)) ≤
      ∫ V : TorusConfig M m, torusBoltzmannWeight M m β V ∂(M.productHaar (TorusSite m)) :=
    integral_mono (integrable_const c) hint fun V => (torusBoltzmannWeight_bounds M m hβ V).1
  simp only [integral_const, probReal_univ, one_smul] at hle
  linarith

private lemma torusGibbsMeasure_isProb_local (M : PCMGroupRep) (m : ℕ) [NeZero m]
    {β : ℝ} (hβ : 0 ≤ β) :
    IsProbabilityMeasure (torusGibbsMeasure M m β) := by
  constructor
  unfold torusGibbsMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hZ : 0 < torusZ M m β := torusZ_pos_local M m hβ
  have hint : Integrable (fun V => torusBoltzmannWeight M m β V / torusZ M m β)
      (M.productHaar (TorusSite m)) :=
    ((continuous_torusBoltzmannWeight M m β).div_const _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnn : ∀ V, 0 ≤ torusBoltzmannWeight M m β V / torusZ M m β :=
    fun V => div_nonneg (Real.exp_nonneg _) (le_of_lt hZ)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)]
  rw [integral_div]
  change ENNReal.ofReal (torusZ M m β / torusZ M m β) = 1
  rw [div_self (ne_of_gt hZ), ENNReal.ofReal_one]

private lemma integral_torusGibbsMeasure (M : PCMGroupRep) (m : ℕ) [NeZero m]
    {β : ℝ} (hβ : 0 ≤ β) (f : TorusConfig M m → ℂ) :
    ∫ V, f V ∂(torusGibbsMeasure M m β) =
      ((torusZ M m β : ℝ) : ℂ)⁻¹ *
        ∫ V, ((torusBoltzmannWeight M m β V : ℝ) : ℂ) * f V ∂(M.productHaar (TorusSite m)) := by
  unfold torusGibbsMeasure
  have hZ : 0 < torusZ M m β := torusZ_pos_local M m hβ
  have hW_meas : Measurable (fun V => torusBoltzmannWeight M m β V / torusZ M m β) :=
    ((continuous_torusBoltzmannWeight M m β).div_const _).measurable
  have hW_nn : ∀ V, 0 ≤ torusBoltzmannWeight M m β V / torusZ M m β :=
    fun V => div_nonneg (Real.exp_nonneg _) (le_of_lt hZ)
  rw [integral_withDensity_eq_integral_toReal_smul (hW_meas.ennreal_ofReal)
    (Filter.Eventually.of_forall fun V => ENNReal.ofReal_lt_top)]
  have hfun : (fun V => (ENNReal.ofReal (torusBoltzmannWeight M m β V / torusZ M m β)).toReal • f V) =
      fun V => ((torusZ M m β : ℝ) : ℂ)⁻¹ * (((torusBoltzmannWeight M m β V : ℝ) : ℂ) * f V) := by
    funext V
    rw [ENNReal.toReal_ofReal (hW_nn V), Complex.real_smul, Complex.ofReal_div, div_eq_inv_mul]
    ring
  rw [hfun, integral_const_mul]

private lemma continuous_periodicExtendTorus (M : PCMGroupRep) (m : ℕ) [NeZero m] :
    Continuous (periodicExtendTorus M m) :=
  continuous_pi fun x => continuous_apply ((x.1 : ZMod m), (x.2 : ZMod m))

/-- Metrizable, Borel, compact, second-countable instances on countable products `ι → M.G`. -/
private lemma pi_metrizableSpace (M : PCMGroupRep) (ι : Type) [Countable ι] :
    TopologicalSpace.MetrizableSpace (ι → M.G) :=
  TopologicalSpace.metrizableSpace_of_t3_secondCountable (ι → M.G)

private lemma pi_borelSpace (M : PCMGroupRep) (ι : Type) [Countable ι] :
    BorelSpace (ι → M.G) :=
  Pi.borelSpace

/-- Existence of an even-square subsequential local limit at every `β > 0`. -/
private lemma exists_even_square_subseq_limit (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ μ : Measure (LatticeConfig M.G), IsEvenSquareSubseqLimit M β μ := by
  have : BorelSpace (LatticeConfig M.G) := pi_borelSpace M LatticeSite
  have : TopologicalSpace.MetrizableSpace (LatticeConfig M.G) := pi_metrizableSpace M LatticeSite
  let ν : ℕ → ProbabilityMeasure (LatticeConfig M.G) := fun n =>
    have : NeZero (2 * (n + 1)) := ⟨by omega⟩
    have : IsProbabilityMeasure (torusGibbsMeasure M (2 * (n + 1)) β) :=
      torusGibbsMeasure_isProb_local M (2 * (n + 1)) hβ
    ⟨Measure.map (periodicExtendTorus M (2 * (n + 1))) (torusGibbsMeasure M (2 * (n + 1)) β),
      ⟨by rw [Measure.map_apply (continuous_periodicExtendTorus M (2 * (n + 1))).measurable MeasurableSet.univ,
            Set.preimage_univ, measure_univ]⟩⟩
  obtain ⟨μP, -, φ, hφ_mono, hφ_tendsto⟩ :=
    isCompact_univ.isSeqCompact (x := ν) (fun _ => Set.mem_univ _)
  refine ⟨(μP : Measure (LatticeConfig M.G)), fun j => φ j + 1, fun j => Nat.succ_le_succ (Nat.zero_le _),
    fun a b hab => Nat.add_lt_add_right (hφ_mono hab) 1, ?_⟩
  intro A F hF_cont _hFA
  let fB : BoundedContinuousFunction (LatticeConfig M.G) ℂ :=
    BoundedContinuousFunction.mkOfCompact ⟨F, hF_cont⟩
  have hT := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hφ_tendsto fB
  refine hT.congr fun j => ?_
  have : NeZero (2 * (φ j + 1)) := ⟨by omega⟩
  change ∫ ω, F ω ∂(Measure.map (periodicExtendTorus M (2 * (φ j + 1)))
      (torusGibbsMeasure M (2 * (φ j + 1)) β)) = _
  rw [integral_map (continuous_periodicExtendTorus M (2 * (φ j + 1))).measurable.aemeasurable
    hF_cont.measurable.aestronglyMeasurable]

/-- Any even-square subsequential local limit is automatically a probability measure. -/
private lemma isProb_of_evenSquareSubseqLimit (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β)
    {μ : Measure (LatticeConfig M.G)} (hlim : IsEvenSquareSubseqLimit M β μ) :
    IsProbabilityMeasure μ := by
  rcases hlim with ⟨k, hk_pos, _, htendsto⟩
  have h1 := htendsto ∅ (fun _ => (1 : ℂ)) continuous_const (fun _ _ _ => rfl)
  have hconst : (fun j =>
      have : NeZero (2 * k j) := ⟨by have := hk_pos j; omega⟩
      ∫ _V : TorusConfig M (2 * k j), (1 : ℂ) ∂(torusGibbsMeasure M (2 * k j) β)) =
      fun _ => (1 : ℂ) := by
    funext j
    have : NeZero (2 * k j) := ⟨by have := hk_pos j; omega⟩
    have : IsProbabilityMeasure (torusGibbsMeasure M (2 * k j) β) :=
      torusGibbsMeasure_isProb_local M (2 * k j) hβ
    simp
  rw [hconst] at h1
  have hint1 : ∫ _ω : LatticeConfig M.G, (1 : ℂ) ∂μ = 1 :=
    tendsto_nhds_unique h1 tendsto_const_nhds
  rw [integral_const, Complex.real_smul, mul_one] at hint1
  have hreal : μ.real Set.univ = 1 := by
    have := congrArg Complex.re hint1
    simpa [Measure.real] using this
  have hne_top : μ Set.univ ≠ ⊤ := by
    intro htop
    have : μ.real Set.univ = 0 := by simp [Measure.real, htop]
    linarith
  exact ⟨by
    have htoReal : (μ Set.univ).toReal = 1 := hreal
    rw [← ENNReal.ofReal_toReal hne_top, htoReal, ENNReal.ofReal_one]⟩

/-- Stone–Weierstrass density of finite-coordinate continuous functions on `ι → M.G`. -/
private lemma exists_local_continuous_approx (M : PCMGroupRep) (ι : Type)
    (f : C(ι → M.G, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset ι) (g : C(ι → M.G, ℂ)),
      (∀ ω₁ ω₂ : ι → M.G, (∀ i ∈ s, ω₁ i = ω₂ i) → g ω₁ = g ω₂) ∧
      ∀ ω : ι → M.G, ‖f ω - g ω‖ < ε := by
  classical
  let A : StarSubalgebra ℂ C(ι → M.G, ℂ) :=
    { carrier := {g : C(ι → M.G, ℂ) |
        ∃ s : Finset ι, ∀ ω₁ ω₂ : ι → M.G, (∀ i ∈ s, ω₁ i = ω₂ i) → g ω₁ = g ω₂}
      mul_mem' := by
        rintro g₁ g₂ ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
        refine ⟨s₁ ∪ s₂, fun ω₁ ω₂ h => ?_⟩
        change g₁ ω₁ * g₂ ω₁ = g₁ ω₂ * g₂ ω₂
        rw [hs₁ ω₁ ω₂ (fun i hi => h i (Finset.mem_union_left s₂ hi)),
            hs₂ ω₁ ω₂ (fun i hi => h i (Finset.mem_union_right s₁ hi))]
      add_mem' := by
        rintro g₁ g₂ ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
        refine ⟨s₁ ∪ s₂, fun ω₁ ω₂ h => ?_⟩
        change g₁ ω₁ + g₂ ω₁ = g₁ ω₂ + g₂ ω₂
        rw [hs₁ ω₁ ω₂ (fun i hi => h i (Finset.mem_union_left s₂ hi)),
            hs₂ ω₁ ω₂ (fun i hi => h i (Finset.mem_union_right s₁ hi))]
      algebraMap_mem' := fun c => ⟨∅, fun _ _ _ => rfl⟩
      star_mem' := by
        rintro g ⟨s, hs⟩
        refine ⟨s, fun ω₁ ω₂ h => ?_⟩
        change star (g ω₁) = star (g ω₂)
        rw [hs ω₁ ω₂ h] }
  have hsep : A.SeparatesPoints := by
    intro ω₁ ω₂ hne
    have hex : ∃ i : ι, ω₁ i ≠ ω₂ i := by
      by_contra h
      push Not at h
      exact hne (funext h)
    rcases hex with ⟨i, hi⟩
    have hρne : M.ρ (ω₁ i) ≠ M.ρ (ω₂ i) := fun h => hi (M.ρ_faithful h)
    have hentry : ∃ a b : Fin M.repDim, M.ρ (ω₁ i) a b ≠ M.ρ (ω₂ i) a b := by
      by_contra h
      push Not at h
      exact hρne (Matrix.ext fun a b => h a b)
    rcases hentry with ⟨a, b, hab⟩
    let g : C(ι → M.G, ℂ) :=
      ⟨fun ω => M.ρ (ω i) a b,
        ((continuous_apply b).comp ((continuous_apply a).comp
          (M.ρ_continuous.comp (continuous_apply i))))⟩
    have hgA : g ∈ A := ⟨{i}, fun u v huv => by
      have := huv i (Finset.mem_singleton_self i)
      simp [g, this]⟩
    exact ⟨g, ⟨g, hgA, rfl⟩, hab⟩
  have hdense : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hf_mem : f ∈ closure (A : Set C(ι → M.G, ℂ)) := by
    have : f ∈ A.topologicalClosure := by rw [hdense]; trivial
    exact this
  rw [Metric.mem_closure_iff] at hf_mem
  rcases hf_mem ε hε with ⟨g, hgA, hdist⟩
  rcases hgA with ⟨s, hs⟩
  refine ⟨s, g, hs, fun ω => ?_⟩
  rw [dist_eq_norm] at hdist
  exact lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm (f - g) ω) hdist

/-- Upgrade even-square subsequential limit from continuous local observables to
ALL continuous observables `C(LatticeConfig M.G, ℂ)`. -/
private lemma tendsto_integral_continuous_of_subseqLimit (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β)
    {μ : Measure (LatticeConfig M.G)}
    {k : ℕ → ℕ} (hk_pos : ∀ j, 1 ≤ k j)
    (htendsto : ∀ (A : Finset LatticeSite) (F : LocalObs M.G),
      Continuous F → SupportedOn A F →
      Filter.Tendsto
        (fun j =>
          haveI : NeZero (2 * k j) := ⟨by have := hk_pos j; omega⟩
          ∫ V : TorusConfig M (2 * k j), F (periodicExtendTorus M (2 * k j) V)
            ∂(torusGibbsMeasure M (2 * k j) β))
        Filter.atTop (nhds (∫ ω, F ω ∂μ)))
    [IsProbabilityMeasure μ]
    (f : C(LatticeConfig M.G, ℂ)) :
    Filter.Tendsto
      (fun j =>
        haveI : NeZero (2 * k j) := ⟨by have := hk_pos j; omega⟩
        ∫ V : TorusConfig M (2 * k j), f (periodicExtendTorus M (2 * k j) V)
          ∂(torusGibbsMeasure M (2 * k j) β))
      Filter.atTop (nhds (∫ ω, f ω ∂μ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨A, g, hg_supp, hfg⟩ := exists_local_continuous_approx M LatticeSite f (by linarith : 0 < ε / 3)
  have hg_tendsto := htendsto A g g.continuous hg_supp
  rw [Metric.tendsto_atTop] at hg_tendsto
  obtain ⟨N, hN⟩ := hg_tendsto (ε / 3) (by linarith)
  refine ⟨N, fun j hj => ?_⟩
  have : NeZero (2 * k j) := ⟨by have := hk_pos j; omega⟩
  have : IsProbabilityMeasure (torusGibbsMeasure M (2 * k j) β) :=
    torusGibbsMeasure_isProb_local M (2 * k j) hβ
  have h1 : ‖(∫ V, f (periodicExtendTorus M (2 * k j) V) ∂(torusGibbsMeasure M (2 * k j) β)) -
      (∫ V, g (periodicExtendTorus M (2 * k j) V) ∂(torusGibbsMeasure M (2 * k j) β))‖ ≤ ε / 3 := by
    have hf_int : Integrable (fun V => f (periodicExtendTorus M (2 * k j) V))
        (torusGibbsMeasure M (2 * k j) β) :=
      (f.continuous.comp (continuous_periodicExtendTorus M (2 * k j))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hg_int : Integrable (fun V => g (periodicExtendTorus M (2 * k j) V))
        (torusGibbsMeasure M (2 * k j) β) :=
      (g.continuous.comp (continuous_periodicExtendTorus M (2 * k j))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hf_int hg_int]
    calc ‖∫ V, (f (periodicExtendTorus M (2 * k j) V) - g (periodicExtendTorus M (2 * k j) V))
            ∂(torusGibbsMeasure M (2 * k j) β)‖
        ≤ ∫ V, ‖f (periodicExtendTorus M (2 * k j) V) - g (periodicExtendTorus M (2 * k j) V)‖
            ∂(torusGibbsMeasure M (2 * k j) β) := norm_integral_le_integral_norm _
      _ ≤ ∫ _V, (ε / 3) ∂(torusGibbsMeasure M (2 * k j) β) :=
          integral_mono (hf_int.sub hg_int).norm (integrable_const _)
            (fun V => le_of_lt (hfg _))
      _ = ε / 3 := by simp
  have h2 : ‖(∫ ω, f ω ∂μ) - (∫ ω, g ω ∂μ)‖ ≤ ε / 3 := by
    have hf_int : Integrable (fun ω => f ω) μ :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hg_int : Integrable (fun ω => g ω) μ :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hf_int hg_int]
    calc ‖∫ ω, (f ω - g ω) ∂μ‖
        ≤ ∫ ω, ‖f ω - g ω‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ω, (ε / 3) ∂μ :=
          integral_mono (hf_int.sub hg_int).norm (integrable_const _)
            (fun ω => le_of_lt (hfg ω))
      _ = ε / 3 := by simp
  have h3 : dist (∫ V, g (periodicExtendTorus M (2 * k j) V) ∂(torusGibbsMeasure M (2 * k j) β))
      (∫ ω, g ω ∂μ) < ε / 3 := hN j hj
  rw [dist_eq_norm] at h3 ⊢
  calc ‖(∫ V, f (periodicExtendTorus M (2 * k j) V) ∂(torusGibbsMeasure M (2 * k j) β)) -
          ∫ ω, f ω ∂μ‖
      = ‖((∫ V, f (periodicExtendTorus M (2 * k j) V) ∂(torusGibbsMeasure M (2 * k j) β)) -
          (∫ V, g (periodicExtendTorus M (2 * k j) V) ∂(torusGibbsMeasure M (2 * k j) β))) +
         ((∫ V, g (periodicExtendTorus M (2 * k j) V) ∂(torusGibbsMeasure M (2 * k j) β)) -
          ∫ ω, g ω ∂μ) -
         ((∫ ω, f ω ∂μ) - ∫ ω, g ω ∂μ)‖ := by ring_nf
    _ ≤ ‖(∫ V, f (periodicExtendTorus M (2 * k j) V) ∂(torusGibbsMeasure M (2 * k j) β)) -
          (∫ V, g (periodicExtendTorus M (2 * k j) V) ∂(torusGibbsMeasure M (2 * k j) β))‖ +
        ‖(∫ V, g (periodicExtendTorus M (2 * k j) V) ∂(torusGibbsMeasure M (2 * k j) β)) -
          ∫ ω, g ω ∂μ‖ +
        ‖(∫ ω, f ω ∂μ) - ∫ ω, g ω ∂μ‖ := by
          have := norm_sub_le
            (((∫ V, f (periodicExtendTorus M (2 * k j) V) ∂(torusGibbsMeasure M (2 * k j) β)) -
              (∫ V, g (periodicExtendTorus M (2 * k j) V) ∂(torusGibbsMeasure M (2 * k j) β))) +
             ((∫ V, g (periodicExtendTorus M (2 * k j) V) ∂(torusGibbsMeasure M (2 * k j) β)) -
              ∫ ω, g ω ∂μ))
            ((∫ ω, f ω ∂μ) - ∫ ω, g ω ∂μ)
          have := norm_add_le
            ((∫ V, f (periodicExtendTorus M (2 * k j) V) ∂(torusGibbsMeasure M (2 * k j) β)) -
              (∫ V, g (periodicExtendTorus M (2 * k j) V) ∂(torusGibbsMeasure M (2 * k j) β)))
            ((∫ V, g (periodicExtendTorus M (2 * k j) V) ∂(torusGibbsMeasure M (2 * k j) β)) -
              ∫ ω, g ω ∂μ)
          linarith
    _ < ε := by linarith

/-- Two Borel probability measures on `LatticeConfig M.G` with identical integrals
against every `f : C(LatticeConfig M.G, ℂ)` are equal. -/
private lemma eq_of_integral_continuous_eq (M : PCMGroupRep)
    (μ₁ μ₂ : Measure (LatticeConfig M.G))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h : ∀ f : C(LatticeConfig M.G, ℂ), ∫ ω, f ω ∂μ₁ = ∫ ω, f ω ∂μ₂) :
    μ₁ = μ₂ := by
  have : BorelSpace (LatticeConfig M.G) := pi_borelSpace M LatticeSite
  have : TopologicalSpace.MetrizableSpace (LatticeConfig M.G) := pi_metrizableSpace M LatticeSite
  let P₁ : ProbabilityMeasure (LatticeConfig M.G) := ⟨μ₁, inferInstance⟩
  let P₂ : ProbabilityMeasure (LatticeConfig M.G) := ⟨μ₂, inferInstance⟩
  have htend : Filter.Tendsto (fun _ : ℕ => P₁) Filter.atTop (nhds P₂) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ]
    intro f
    have heq : ∫ ω, f ω ∂μ₁ = ∫ ω, f ω ∂μ₂ := h ⟨f, f.continuous⟩
    change Filter.Tendsto (fun _ : ℕ => ∫ ω, f ω ∂μ₁) Filter.atTop (nhds (∫ ω, f ω ∂μ₂))
    rw [heq]
    exact tendsto_const_nhds
  have hP : P₁ = P₂ := tendsto_nhds_unique tendsto_const_nhds htend
  exact congrArg ProbabilityMeasure.toMeasure hP

/-- Permutation invariance of `productHaar` under any `Equiv`. -/
private lemma integral_productHaar_comp_equiv (M : PCMGroupRep) {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] (e : ι₁ ≃ ι₂)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (ι₁ → M.G) → E) :
    ∫ V : ι₂ → M.G, f (fun i => V (e i)) ∂(M.productHaar ι₂) =
      ∫ W : ι₁ → M.G, f W ∂(M.productHaar ι₁) := by
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : ι₁ => M.G) e.symm)
      (M.productHaar ι₂) (M.productHaar ι₁) :=
    measurePreserving_piCongrLeft (fun _ : ι₁ => M.haarProb) e.symm
  have hfun : (fun V : ι₂ → M.G => f (fun i => V (e i))) =
      fun V => f (MeasurableEquiv.piCongrLeft (fun _ : ι₁ => M.G) e.symm V) := by
    funext V
    congr 1; funext i
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rw [hfun]
  exact hmp.integral_comp' f

/-- Translation invariance of any even-square subsequential local limit. -/
private lemma transInv_of_evenSquareSubseqLimit (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β)
    {μ : Measure (LatticeConfig M.G)} [IsProbabilityMeasure μ]
    (hlim : IsEvenSquareSubseqLimit M β μ) :
    IsTranslationInvariant M μ := by
  rcases hlim with ⟨k, hk_pos, _, htendsto⟩
  intro dx dy
  have : IsProbabilityMeasure (Measure.map (shiftLattice dx dy) μ) :=
    ⟨by rw [Measure.map_apply (measurable_shiftLattice M dx dy) MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
  apply eq_of_integral_continuous_eq M
  intro f
  have hf_shift : Continuous (fun ω : LatticeConfig M.G => f (shiftLattice dx dy ω)) :=
    f.continuous.comp (continuous_pi fun x => continuous_apply (x.1 + dx, x.2 + dy))
  rw [integral_map (measurable_shiftLattice M dx dy).aemeasurable
    f.continuous.measurable.aestronglyMeasurable]
  have hT1 := tendsto_integral_continuous_of_subseqLimit M hβ hk_pos htendsto ⟨_, hf_shift⟩
  have hT2 := tendsto_integral_continuous_of_subseqLimit M hβ hk_pos htendsto f
  have heq_seq : ∀ j,
      (have : NeZero (2 * k j) := ⟨by have := hk_pos j; omega⟩
       ∫ V : TorusConfig M (2 * k j), f (shiftLattice dx dy (periodicExtendTorus M (2 * k j) V))
         ∂(torusGibbsMeasure M (2 * k j) β)) =
      (have : NeZero (2 * k j) := ⟨by have := hk_pos j; omega⟩
       ∫ V : TorusConfig M (2 * k j), f (periodicExtendTorus M (2 * k j) V)
         ∂(torusGibbsMeasure M (2 * k j) β)) := by
    intro j
    have : NeZero (2 * k j) := ⟨by have := hk_pos j; omega⟩
    set m := 2 * k j
    let e : TorusSite m ≃ TorusSite m :=
      { toFun := fun x => (x.1 + (dx : ZMod m), x.2 + (dy : ZMod m))
        invFun := fun x => (x.1 - (dx : ZMod m), x.2 - (dy : ZMod m))
        left_inv := fun x => by ext <;> simp
        right_inv := fun x => by ext <;> simp }
    have hE_inv : ∀ V : TorusConfig M m,
        torusSqChordEnergy M (fun x => V (e x)) = torusSqChordEnergy M V := by
      intro V
      unfold torusSqChordEnergy torusEdgeChord
      refine Fintype.sum_equiv e _ _ fun x => ?_
      dsimp only
      have hx : e (x + stepX m) = e x + stepX m := by
        ext <;> simp [e, stepX]; ring
      have hy : e (x + stepY m) = e x + stepY m := by
        ext <;> simp [e, stepY]; ring
      rw [hx, hy]
    have hW_inv : ∀ V : TorusConfig M m,
        torusBoltzmannWeight M m β (fun x => V (e x)) = torusBoltzmannWeight M m β V := by
      intro V; unfold torusBoltzmannWeight; rw [hE_inv V]
    have hExt : ∀ V : TorusConfig M m,
        shiftLattice dx dy (periodicExtendTorus M m V) =
          periodicExtendTorus M m (fun x => V (e x)) := by
      intro V; funext x
      simp [shiftLattice, periodicExtendTorus, e]
    dsimp only
    rw [integral_torusGibbsMeasure M m hβ _, integral_torusGibbsMeasure M m hβ _]
    congr 1
    have hfun : (fun V : TorusConfig M m =>
        ((torusBoltzmannWeight M m β V : ℝ) : ℂ) * f (shiftLattice dx dy (periodicExtendTorus M m V))) =
        fun V => ((torusBoltzmannWeight M m β (fun x => V (e x)) : ℝ) : ℂ) *
          f (periodicExtendTorus M m (fun x => V (e x))) := by
      funext V; rw [hW_inv V, hExt V]
    rw [hfun]
    exact integral_productHaar_comp_equiv M e
      (fun W => ((torusBoltzmannWeight M m β W : ℝ) : ℂ) * f (periodicExtendTorus M m W))
  have hT1' := hT1.congr heq_seq
  exact tendsto_nhds_unique hT1' hT2

/-- Site-reflection invariance of any even-square subsequential local limit. -/
private lemma siteReflectInv_of_evenSquareSubseqLimit (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β)
    {μ : Measure (LatticeConfig M.G)} [IsProbabilityMeasure μ]
    (hlim : IsEvenSquareSubseqLimit M β μ) :
    Measure.map siteReflect μ = μ := by
  rcases hlim with ⟨k, hk_pos, _, htendsto⟩
  have : IsProbabilityMeasure (Measure.map siteReflect μ) :=
    ⟨by rw [Measure.map_apply (measurable_siteReflect M) MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
  apply eq_of_integral_continuous_eq M
  intro f
  have hf_ref : Continuous (fun ω : LatticeConfig M.G => f (siteReflect ω)) :=
    f.continuous.comp (continuous_pi fun x => continuous_apply (-x.1, x.2))
  rw [integral_map (measurable_siteReflect M).aemeasurable
    f.continuous.measurable.aestronglyMeasurable]
  have hT1 := tendsto_integral_continuous_of_subseqLimit M hβ hk_pos htendsto ⟨_, hf_ref⟩
  have hT2 := tendsto_integral_continuous_of_subseqLimit M hβ hk_pos htendsto f
  have heq_seq : ∀ j,
      (have : NeZero (2 * k j) := ⟨by have := hk_pos j; omega⟩
       ∫ V : TorusConfig M (2 * k j), f (siteReflect (periodicExtendTorus M (2 * k j) V))
         ∂(torusGibbsMeasure M (2 * k j) β)) =
      (have : NeZero (2 * k j) := ⟨by have := hk_pos j; omega⟩
       ∫ V : TorusConfig M (2 * k j), f (periodicExtendTorus M (2 * k j) V)
         ∂(torusGibbsMeasure M (2 * k j) β)) := by
    intro j
    have : NeZero (2 * k j) := ⟨by have := hk_pos j; omega⟩
    set m := 2 * k j
    let e : TorusSite m ≃ TorusSite m :=
      { toFun := fun x => (-x.1, x.2)
        invFun := fun x => (-x.1, x.2)
        left_inv := fun x => by ext <;> simp
        right_inv := fun x => by ext <;> simp }
    have hE_inv : ∀ V : TorusConfig M m,
        torusSqChordEnergy M (fun x => V (e x)) = torusSqChordEnergy M V := by
      intro V
      unfold torusSqChordEnergy torusEdgeChord
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      · let eH : TorusSite m ≃ TorusSite m :=
          { toFun := fun x => (-x.1 - 1, x.2)
            invFun := fun x => (-x.1 - 1, x.2)
            left_inv := fun x => by ext <;> simp [sub_eq_add_neg]
            right_inv := fun x => by ext <;> simp [sub_eq_add_neg] }
        refine Fintype.sum_equiv eH _ _ fun x => ?_
        dsimp only
        have h1 : e (x + stepX m) = eH x := by
          ext <;> simp [e, eH, stepX, sub_eq_add_neg, add_comm]
        have h2 : e x = eH x + stepX m := by
          ext <;> simp [e, eH, stepX, sub_eq_add_neg]
        rw [h1, h2, chordDist_symm]
      · refine Fintype.sum_equiv e _ _ fun x => ?_
        dsimp only
        have hy : e (x + stepY m) = e x + stepY m := by
          ext <;> simp [e, stepY]
        rw [hy]
    have hW_inv : ∀ V : TorusConfig M m,
        torusBoltzmannWeight M m β (fun x => V (e x)) = torusBoltzmannWeight M m β V := by
      intro V; unfold torusBoltzmannWeight; rw [hE_inv V]
    have hExt : ∀ V : TorusConfig M m,
        siteReflect (periodicExtendTorus M m V) =
          periodicExtendTorus M m (fun x => V (e x)) := by
      intro V; funext x
      simp [siteReflect, periodicExtendTorus, e]
    dsimp only
    rw [integral_torusGibbsMeasure M m hβ _, integral_torusGibbsMeasure M m hβ _]
    congr 1
    have hfun : (fun V : TorusConfig M m =>
        ((torusBoltzmannWeight M m β V : ℝ) : ℂ) * f (siteReflect (periodicExtendTorus M m V))) =
        fun V => ((torusBoltzmannWeight M m β (fun x => V (e x)) : ℝ) : ℂ) *
          f (periodicExtendTorus M m (fun x => V (e x))) := by
      funext V; rw [hW_inv V, hExt V]
    rw [hfun]
    exact integral_productHaar_comp_equiv M e
      (fun W => ((torusBoltzmannWeight M m β W : ℝ) : ℂ) * f (periodicExtendTorus M m W))
  have hT1' := hT1.congr heq_seq
  exact tendsto_nhds_unique hT1' hT2

/-- `L^p` approximation (`p = 1` or `p = 2`) of bounded measurable functions on a
countable product `ι → M.G` by continuous functions `C(ι → M.G, ℂ)`. -/
private lemma exists_continuous_L2_approx_on_pi (M : PCMGroupRep) (ι : Type) [Countable ι]
    (ν : Measure (ι → M.G)) [IsProbabilityMeasure ν]
    (f : (ι → M.G) → ℂ) (hf_meas : Measurable f) (C : ℝ) (_hC : 0 ≤ C) (hf_bdd : ∀ x, ‖f x‖ ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(ι → M.G, ℂ), ∫ x, ‖f x - g x‖ ^ 2 ∂ν < ε ^ 2 := by
  have : BorelSpace (ι → M.G) := pi_borelSpace M ι
  have : TopologicalSpace.MetrizableSpace (ι → M.G) := pi_metrizableSpace M ι
  have : ν.WeaklyRegular :=
    (Measure.InnerRegularWRT.of_pseudoMetrizableSpace ν).weaklyRegular_of_finite ν
  have hf_memLp : MemLp f 2 ν :=
    MemLp.of_bound hf_meas.aestronglyMeasurable C (Filter.Eventually.of_forall hf_bdd)
  have hdense := ContinuousMap.toLp_denseRange (α := ι → M.G) (E := ℂ) (p := 2) ν ℂ (by norm_num)
  have hmem : hf_memLp.toLp f ∈ closure (Set.range (ContinuousMap.toLp (α := ι → M.G) (E := ℂ) 2 ν ℂ)) :=
    hdense _
  rw [Metric.mem_closure_iff] at hmem
  obtain ⟨_, ⟨g, rfl⟩, hdist⟩ := hmem ε hε
  refine ⟨g, ?_⟩
  have hnorm_lt : ‖hf_memLp.toLp f - ContinuousMap.toLp 2 ν ℂ g‖ < ε := by
    simpa [dist_eq_norm] using hdist
  have hae : (fun x => (hf_memLp.toLp f - ContinuousMap.toLp 2 ν ℂ g) x) =ᵐ[ν]
      fun x => f x - g x := by
    have h1 := MemLp.coeFn_toLp hf_memLp
    have h2 := ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℂ) g
    have h3 := Lp.coeFn_sub (hf_memLp.toLp f) (ContinuousMap.toLp 2 ν ℂ g)
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    simpa [Pi.sub_apply] using hx3.trans (congrArg₂ (· - ·) hx1 hx2)
  have hnorm_eq : ‖hf_memLp.toLp f - ContinuousMap.toLp 2 ν ℂ g‖ ^ 2 = ∫ x, ‖f x - g x‖ ^ 2 ∂ν := by
    rw [Lp.norm_def, ← ENNReal.toReal_pow,
      eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num),
      eLpNorm'_eq_lintegral_enorm]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
    have hae' : (fun x => (↑(↑(hf_memLp.toLp f) - ContinuousMap.toAEEqFun ν g) : (ι → M.G) → ℂ) x) =ᵐ[ν]
        fun x => f x - g x := hae
    have hl : (∫⁻ a, ‖(↑(↑(hf_memLp.toLp f) - ContinuousMap.toAEEqFun ν g) : (ι → M.G) → ℂ) a‖ₑ ^ (2 : ℕ) ∂ν) =
        ∫⁻ x, ENNReal.ofReal (‖f x - g x‖ ^ 2) ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae'] with x hx
      rw [hx, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [hl]
    have hint : Integrable (fun x => ‖f x - g x‖ ^ 2) ν := by
      have hg_bdd : ∀ x, ‖g x‖ ≤ ‖g‖ := fun x => ContinuousMap.norm_coe_le_norm g x
      refine (integrable_const ((C + ‖g‖) ^ 2)).mono'
        ((hf_meas.sub g.continuous.measurable).norm.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have htri : ‖f x - g x‖ ≤ C + ‖g‖ :=
        le_trans (norm_sub_le _ _) (add_le_add (hf_bdd x) (hg_bdd x))
      nlinarith [norm_nonneg (f x - g x)]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => sq_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
    all_goals exact Lp.aestronglyMeasurable _
  rw [← hnorm_eq]
  exact sq_lt_sq' (by linarith [norm_nonneg (hf_memLp.toLp f - ContinuousMap.toLp 2 ν ℂ g)]) hnorm_lt

private lemma exists_continuous_L1_approx_on_pi (M : PCMGroupRep) (ι : Type) [Countable ι]
    (ν : Measure (ι → M.G)) [IsProbabilityMeasure ν]
    (f : (ι → M.G) → ℂ) (hf_meas : Measurable f) (C : ℝ) (hC : 0 ≤ C) (hf_bdd : ∀ x, ‖f x‖ ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(ι → M.G, ℂ), ∫ x, ‖f x - g x‖ ∂ν < ε := by
  obtain ⟨g, hg⟩ := exists_continuous_L2_approx_on_pi M ι ν f hf_meas C hC hf_bdd hε
  refine ⟨g, ?_⟩
  have hg_bdd : ∀ x, ‖g x‖ ≤ ‖g‖ := fun x => ContinuousMap.norm_coe_le_norm g x
  have hint1 : Integrable (fun x => ‖f x - g x‖) ν :=
    (integrable_const (C + ‖g‖)).mono' (hf_meas.sub g.continuous.measurable).norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact le_trans (norm_sub_le _ _) (add_le_add (hf_bdd x) (hg_bdd x)))
  have hint2 : Integrable (fun x => ‖f x - g x‖ ^ 2) ν :=
    (integrable_const ((C + ‖g‖) ^ 2)).mono'
      ((hf_meas.sub g.continuous.measurable).norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have htri : ‖f x - g x‖ ≤ C + ‖g‖ :=
          le_trans (norm_sub_le _ _) (add_le_add (hf_bdd x) (hg_bdd x))
        nlinarith [norm_nonneg (f x - g x)])
  -- Cauchy-Schwarz: (∫ ‖f - g‖)² ≤ ∫ ‖f - g‖² via 0 ≤ ∫ (‖f - g‖ - m)²
  set m : ℝ := ∫ x, ‖f x - g x‖ ∂ν
  have hnn : 0 ≤ ∫ x, (‖f x - g x‖ - m) ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have hexp : ∫ x, (‖f x - g x‖ - m) ^ 2 ∂ν = (∫ x, ‖f x - g x‖ ^ 2 ∂ν) - m ^ 2 := by
    have hfun : (fun x => (‖f x - g x‖ - m) ^ 2) =
        fun x => ((fun y => ‖f y - g y‖ ^ 2) - fun y => (2 * m) * ‖f y - g y‖) x + m ^ 2 := by
      funext x; simp only [Pi.sub_apply]; ring
    have h1 := integral_add (hint2.sub (hint1.const_mul (2 * m))) (integrable_const (m ^ 2))
    have h2 := integral_sub hint2 (hint1.const_mul (2 * m))
    rw [hfun, h1]
    simp only [Pi.sub_apply]
    rw [h2, integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    change (∫ x, ‖f x - g x‖ ^ 2 ∂ν) - 2 * m * m + m ^ 2 = _
    ring
  have hm_sq : m ^ 2 ≤ ∫ x, ‖f x - g x‖ ^ 2 ∂ν := by linarith
  have hm_nn : 0 ≤ m := integral_nonneg fun _ => norm_nonneg _
  nlinarith

/-! ### Site and Bond Reflection Positivity (`siteRP`, `bondRP`) -/

private lemma integral_productHaar_sum (M : PCMGroupRep) {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (ι₁ ⊕ ι₂ → M.G) → E)
    (hf : Integrable (fun p : (ι₁ → M.G) × (ι₂ → M.G) => f (Sum.elim p.1 p.2))
        ((M.productHaar ι₁).prod (M.productHaar ι₂))) :
    ∫ W : ι₁ ⊕ ι₂ → M.G, f W ∂(M.productHaar (ι₁ ⊕ ι₂)) =
      ∫ V₁ : ι₁ → M.G, ∫ V₂ : ι₂ → M.G, f (Sum.elim V₁ V₂)
        ∂(M.productHaar ι₂) ∂(M.productHaar ι₁) := by
  have hmp : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι₁ ⊕ ι₂ => M.G))
      (M.productHaar (ι₁ ⊕ ι₂))
      ((M.productHaar ι₁).prod (M.productHaar ι₂)) :=
    measurePreserving_sumPiEquivProdPi (fun _ : ι₁ ⊕ ι₂ => M.haarProb)
  have hfun : f = fun W =>
      (fun p : (ι₁ → M.G) × (ι₂ → M.G) => f (Sum.elim p.1 p.2))
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι₁ ⊕ ι₂ => M.G) W) := by
    funext W
    congr 1
    funext x
    cases x <;> rfl
  conv_lhs => rw [hfun]
  rw [hmp.integral_comp' (fun p : (ι₁ → M.G) × (ι₂ → M.G) => f (Sum.elim p.1 p.2)),
    integral_prod _ hf]

private lemma zmod_neg_val {m : ℕ} [NeZero m] (a : ZMod m) (ha : 0 < a.val) :
    (-a).val = m - a.val := by
  have hm : 0 < m := NeZero.pos m
  have ha_lt : a.val < m := a.val_lt
  have hcast : ((-a).val : ZMod m) = ((m - a.val : ℕ) : ZMod m) := by
    rw [ZMod.natCast_zmod_val, Nat.cast_sub (le_of_lt ha_lt), ZMod.natCast_self, zero_sub,
      ZMod.natCast_zmod_val]
  have hlt : m - a.val < m := by omega
  have h1 : ((-a).val : ZMod m).val = (m - a.val) := by
    rw [hcast, ZMod.val_natCast_of_lt hlt]
  simpa [ZMod.val_natCast_of_lt (-a).val_lt] using h1

private lemma zmod_intCast_val_of_nonneg_lt {m : ℕ} [NeZero m] {x : ℤ}
    (hx0 : 0 ≤ x) (hxm : x < (m : ℤ)) :
    ((x : ZMod m)).val = x.toNat := by
  have hlt : x.toNat < m := by omega
  have hxeq : (x : ZMod m) = ((x.toNat : ℕ) : ZMod m) := by
    have : x = (x.toNat : ℤ) := (Int.toNat_of_nonneg hx0).symm
    conv_lhs => rw [this]
    norm_cast
  rw [hxeq, ZMod.val_natCast_of_lt hlt]

private lemma torus_siteRP_continuous (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β)
    (k : ℕ) (hk : 1 ≤ k) (A : Finset LatticeSite) (F : LocalObs M.G)
    (hF_cont : Continuous F) (hFA : SupportedOn A F)
    (hA_range : ∀ x ∈ A, 0 ≤ x.1 ∧ x.1 < (k : ℤ)) :
    have : NeZero (2 * k) := ⟨by omega⟩
    0 ≤ (∫ V : TorusConfig M (2 * k),
      star (F (siteReflect (periodicExtendTorus M (2 * k) V))) *
        F (periodicExtendTorus M (2 * k) V)
      ∂(torusGibbsMeasure M (2 * k) β)).re := by
  have : NeZero (2 * k) := ⟨by omega⟩
  set m := 2 * k
  have hm_eq : m = 2 * k := rfl
  let P0 : TorusSite m → Prop := fun x => x.1.val = 0 ∨ x.1.val = k
  let Ppos : TorusSite m → Prop := fun x => 0 < x.1.val ∧ x.1.val < k
  let _ : DecidablePred P0 := fun x => inferInstanceAs (Decidable (x.1.val = 0 ∨ x.1.val = k))
  let _ : DecidablePred Ppos := fun x => inferInstanceAs (Decidable (0 < x.1.val ∧ x.1.val < k))
  have hneg_pos : ∀ x : TorusSite m, ¬ P0 x → ¬ Ppos x → Ppos (-x.1, x.2) := by
    intro x h0 hp
    have hlt : x.1.val < m := x.1.val_lt
    have hk_lt : k < x.1.val := by
      simp only [P0, Ppos, not_or, not_and_or, not_lt] at h0 hp
      omega
    have hval : (-x.1).val = m - x.1.val := zmod_neg_val x.1 (by omega)
    dsimp only [Ppos]
    rw [hval]; omega
  have hneg_not_P0 : ∀ x : TorusSite m, Ppos x → ¬ P0 (-x.1, x.2) := by
    intro x hp
    have hval : (-x.1).val = m - x.1.val := zmod_neg_val x.1 hp.1
    simp only [P0, hval]; omega
  have hneg_not_Ppos : ∀ x : TorusSite m, Ppos x → ¬ Ppos (-x.1, x.2) := by
    intro x hp
    have hval : (-x.1).val = m - x.1.val := zmod_neg_val x.1 hp.1
    simp only [Ppos, hval]; omega
  let eSplit : TorusSite m ≃ {x : TorusSite m // P0 x} ⊕
      ({x : TorusSite m // Ppos x} ⊕ {x : TorusSite m // Ppos x}) :=
    { toFun := fun x =>
        if h0 : P0 x then Sum.inl ⟨x, h0⟩
        else if hp : Ppos x then Sum.inr (Sum.inl ⟨x, hp⟩)
        else Sum.inr (Sum.inr ⟨(-x.1, x.2), hneg_pos x h0 hp⟩)
      invFun := fun s => match s with
        | Sum.inl x => x.1
        | Sum.inr (Sum.inl x) => x.1
        | Sum.inr (Sum.inr x) => (-x.1.1, x.1.2)
      left_inv := fun x => by
        by_cases h0 : P0 x
        · simp [h0]
        · by_cases hp : Ppos x
          · simp [h0, hp]
          · simp [h0, hp]
      right_inv := fun s => by
        rcases s with ⟨x, h0⟩ | (⟨x, hp⟩ | ⟨x, hp⟩)
        · simp [h0]
        · have hn0 : ¬ P0 x := by simp only [P0, Ppos] at hp ⊢; omega
          simp [hn0, hp]
        · have hn0 := hneg_not_P0 x hp
          have hnp := hneg_not_Ppos x hp
          simp [hn0, hnp] }
  let merge : ({x : TorusSite m // P0 x} → M.G) →
      ({x : TorusSite m // Ppos x} → M.G) →
      ({x : TorusSite m // Ppos x} → M.G) → TorusConfig M m :=
    fun V0 Vp Vm x => Sum.elim V0 (Sum.elim Vp Vm) (eSplit x)
  have hmerge_cont : Continuous (fun p : ({x : TorusSite m // P0 x} → M.G) ×
      (({x : TorusSite m // Ppos x} → M.G) × ({x : TorusSite m // Ppos x} → M.G)) =>
      merge p.1 p.2.1 p.2.2) := by
    refine continuous_pi fun x => ?_
    dsimp only [merge]
    cases eSplit x with
    | inl x0 => exact (continuous_apply x0).comp continuous_fst
    | inr s =>
      cases s with
      | inl xp => exact (continuous_apply xp).comp (continuous_fst.comp continuous_snd)
      | inr xm => exact (continuous_apply xm).comp (continuous_snd.comp continuous_snd)
  have hmerge_refl : ∀ V0 Vp Vm (x : TorusSite m),
      merge V0 Vp Vm (-x.1, x.2) = merge V0 Vm Vp x := by
    intro V0 Vp Vm x
    dsimp only [merge, eSplit, Equiv.coe_fn_mk]
    by_cases h0 : P0 x
    · have h0' : (-x.1, x.2) = x := by
        rcases h0 with hx0 | hxk
        · have hx : x.1 = 0 := by rw [← ZMod.natCast_zmod_val x.1, hx0]; simp
          ext
          · simp [hx]
          · rfl
        · have hx : x.1 = (k : ZMod m) := by rw [← ZMod.natCast_zmod_val x.1, hxk]
          have hnegk : -(k : ZMod m) = (k : ZMod m) := by
            have h2k : ((2 * k : ℕ) : ZMod m) = 0 := ZMod.natCast_self m
            have hsum : (k : ZMod m) + (k : ZMod m) = 0 := by
              rw [← two_mul]; exact_mod_cast h2k
            exact neg_eq_iff_add_eq_zero.mpr hsum
          ext
          · simp [hx, hnegk]
          · rfl
      simp [h0', h0]
    · by_cases hp : Ppos x
      · have hn0 := hneg_not_P0 x hp
        have hnp := hneg_not_Ppos x hp
        simp [h0, hp, hn0, hnp]
      · have hp' := hneg_pos x h0 hp
        have hn0' : ¬ P0 (-x.1, x.2) := by simp only [P0, Ppos] at hp' ⊢; omega
        simp [h0, hp, hn0', hp']
  have hmerge_le : ∀ V0 Vp Vm Vm' (x : TorusSite m),
      x.1.val ≤ k → merge V0 Vp Vm x = merge V0 Vp Vm' x := by
    intro V0 Vp Vm Vm' x hx
    dsimp only [merge, eSplit, Equiv.coe_fn_mk]
    by_cases h0 : P0 x
    · simp [h0]
    · have hp : Ppos x := by simp only [P0, Ppos] at h0 ⊢; omega
      simp [h0, hp]
  -- Define E0 (depends only on V0) and Epos (depends only on V0, U)
  let E0 : ({x : TorusSite m // P0 x} → M.G) → ℝ := fun V0 =>
    ∑ x ∈ Finset.univ.filter P0,
      M.chordDist (merge V0 (fun _ => 1) (fun _ => 1) x)
        (merge V0 (fun _ => 1) (fun _ => 1) (x + stepY m)) ^ 2
  let Epos : ({x : TorusSite m // P0 x} → M.G) → ({x : TorusSite m // Ppos x} → M.G) → ℝ :=
    fun V0 U =>
      (∑ x ∈ Finset.univ.filter Ppos,
        M.chordDist (merge V0 U U x) (merge V0 U U (x + stepY m)) ^ 2) +
      (∑ x ∈ Finset.univ.filter (fun x : TorusSite m => x.1.val < k),
        M.chordDist (merge V0 U U x) (merge V0 U U (x + stepX m)) ^ 2)
  have hE_split : ∀ V0 Vp Vm,
      torusSqChordEnergy M (merge V0 Vp Vm) = E0 V0 + Epos V0 Vp + Epos V0 Vm := by
    intro V0 Vp Vm
    unfold torusSqChordEnergy torusEdgeChord
    rw [Finset.sum_add_distrib]
    -- Split vertical sum into P0, Ppos, and ¬P0 ∧ ¬Ppos
    have hV_split :
        ∑ x : TorusSite m, M.chordDist (merge V0 Vp Vm x) (merge V0 Vp Vm (x + stepY m)) ^ 2 =
        E0 V0 +
        (∑ x ∈ Finset.univ.filter Ppos, M.chordDist (merge V0 Vp Vp x) (merge V0 Vp Vp (x + stepY m)) ^ 2) +
        (∑ x ∈ Finset.univ.filter Ppos, M.chordDist (merge V0 Vm Vm x) (merge V0 Vm Vm (x + stepY m)) ^ 2) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P0]
      have h1 : ∑ x ∈ Finset.univ.filter P0,
          M.chordDist (merge V0 Vp Vm x) (merge V0 Vp Vm (x + stepY m)) ^ 2 = E0 V0 := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx0 : P0 x := (Finset.mem_filter.mp hx).2
        have hxy0 : P0 (x + stepY m) := by simpa [P0, stepY] using hx0
        have heq1 : merge V0 Vp Vm x = merge V0 (fun _ => 1) (fun _ => 1) x := by
          simp [merge, eSplit, hx0]
        have heq2 : merge V0 Vp Vm (x + stepY m) = merge V0 (fun _ => 1) (fun _ => 1) (x + stepY m) := by
          simp [merge, eSplit, hxy0]
        rw [heq1, heq2]
      rw [h1, ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun x => ¬ P0 x) Ppos]
      rw [add_assoc]
      congr 1
      have hflt1 : (Finset.univ.filter fun x => ¬ P0 x).filter Ppos = Finset.univ.filter Ppos := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P0, Ppos]
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨by omega, h⟩
      rw [hflt1]
      congr 1
      · refine Finset.sum_congr rfl fun x hx => ?_
        have hxp : Ppos x := (Finset.mem_filter.mp hx).2
        have hxyp : Ppos (x + stepY m) := by simpa [Ppos, stepY] using hxp
        rw [hmerge_le V0 Vp Vm Vp x (le_of_lt hxp.2),
            hmerge_le V0 Vp Vm Vp (x + stepY m) (le_of_lt hxyp.2)]
      · refine Finset.sum_bij (fun x _ => (-x.1, x.2)) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hneg_pos x hx.1 hx.2
        · intro x₁ _ x₂ _ h
          have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          dsimp only at h1 h2
          ext
          · exact neg_inj.mp h1
          · exact h2
        · intro y hy
          have hyp : Ppos y := (Finset.mem_filter.mp hy).2
          refine ⟨(-y.1, y.2), ?_, by ext <;> simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hneg_not_P0 y hyp, hneg_not_Ppos y hyp⟩
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hxp' := hneg_pos x hx.1 hx.2
          have hxyp' : Ppos ((-x.1, x.2) + stepY m) := by simpa [Ppos, stepY] using hxp'
          have hstep : (-x.1, x.2) + stepY m = (-(x + stepY m).1, (x + stepY m).2) := by
            ext <;> simp [stepY]
          rw [← hmerge_refl V0 Vm Vp x, ← hmerge_refl V0 Vm Vp (x + stepY m), ← hstep]
          rw [hmerge_le V0 Vm Vp Vm (-x.1, x.2) (le_of_lt hxp'.2),
              hmerge_le V0 Vm Vp Vm ((-x.1, x.2) + stepY m) (le_of_lt hxyp'.2)]
    -- Split horizontal sum into x.1.val < k and ¬(x.1.val < k)
    have hH_split :
        ∑ x : TorusSite m, M.chordDist (merge V0 Vp Vm x) (merge V0 Vp Vm (x + stepX m)) ^ 2 =
        (∑ x ∈ Finset.univ.filter (fun x : TorusSite m => x.1.val < k),
          M.chordDist (merge V0 Vp Vp x) (merge V0 Vp Vp (x + stepX m)) ^ 2) +
        (∑ x ∈ Finset.univ.filter (fun x : TorusSite m => x.1.val < k),
          M.chordDist (merge V0 Vm Vm x) (merge V0 Vm Vm (x + stepX m)) ^ 2) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : TorusSite m => x.1.val < k)]
      congr 1
      · refine Finset.sum_congr rfl fun x hx => ?_
        have hxk : x.1.val < k := (Finset.mem_filter.mp hx).2
        have hxk1 : (x + stepX m).1.val ≤ k := by
          have : (x + stepX m).1 = ((x.1.val + 1 : ℕ) : ZMod m) := by
            change x.1 + 1 = _; rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
          rw [this, ZMod.val_natCast_of_lt (by omega)]
          omega
        rw [hmerge_le V0 Vp Vm Vp x (le_of_lt hxk), hmerge_le V0 Vp Vm Vp (x + stepX m) hxk1]
      · refine Finset.sum_bij (fun x _ => (-x.1 - 1, x.2)) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx ⊢
          have hx_lt : x.1.val < m := x.1.val_lt
          have hval : (-x.1 - 1).val = m - 1 - x.1.val := by
            have hcast : (-x.1 - 1 : ZMod m) = ((m - 1 - x.1.val : ℕ) : ZMod m) := by
              rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self,
                ZMod.natCast_zmod_val, Nat.cast_one]
              ring
            rw [hcast, ZMod.val_natCast_of_lt (by omega)]
          rw [hval]; omega
        · intro x₁ _ x₂ _ h
          have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          dsimp only at h1 h2
          ext
          · have : -x₁.1 = -x₂.1 := sub_left_inj.mp h1
            exact neg_inj.mp this
          · exact h2
        · intro y hy
          have hyk : y.1.val < k := (Finset.mem_filter.mp hy).2
          refine ⟨(-y.1 - 1, y.2), ?_, by ext <;> simp [sub_eq_add_neg]⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
          have hval : (-y.1 - 1).val = m - 1 - y.1.val := by
            have hcast : (-y.1 - 1 : ZMod m) = ((m - 1 - y.1.val : ℕ) : ZMod m) := by
              rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self,
                ZMod.natCast_zmod_val, Nat.cast_one]
              ring
            rw [hcast, ZMod.val_natCast_of_lt (by omega)]
          rw [hval]; omega
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
          have hx_lt : x.1.val < m := x.1.val_lt
          set y : TorusSite m := (-x.1 - 1, x.2)
          have hyk : y.1.val < k := by
            have hcast : (-x.1 - 1 : ZMod m) = ((m - 1 - x.1.val : ℕ) : ZMod m) := by
              rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self,
                ZMod.natCast_zmod_val, Nat.cast_one]
              ring
            change (-x.1 - 1 : ZMod m).val < k
            rw [hcast, ZMod.val_natCast_of_lt (by omega)]; omega
          have hyk1 : (y + stepX m).1.val ≤ k := by
            have : (y + stepX m).1 = ((y.1.val + 1 : ℕ) : ZMod m) := by
              change y.1 + 1 = _; rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
            rw [this, ZMod.val_natCast_of_lt (by omega)]; omega
          have heq1 : (-y.1, y.2) = x + stepX m := by
            ext <;> simp [y, stepX, sub_eq_add_neg, add_comm]
          have heq2 : (-(y + stepX m).1, (y + stepX m).2) = x := by
            ext <;> simp [y, stepX, sub_eq_add_neg]
          rw [← heq1, ← heq2, hmerge_refl V0 Vp Vm (y + stepX m), hmerge_refl V0 Vp Vm y,
            chordDist_symm, hmerge_le V0 Vm Vp Vm y (le_of_lt hyk),
            hmerge_le V0 Vm Vp Vm (y + stepX m) hyk1]
    rw [hV_split, hH_split]
    dsimp only [Epos]
    ring
  -- Observable factorization: F (ext (merge V0 Vp Vm)) = f V0 Vp, F (siteReflect ...) = f V0 Vm
  let f : ({x : TorusSite m // P0 x} → M.G) → ({x : TorusSite m // Ppos x} → M.G) → ℂ :=
    fun V0 U => F (periodicExtendTorus M m (merge V0 U U))
  have hf_pos : ∀ V0 Vp Vm, F (periodicExtendTorus M m (merge V0 Vp Vm)) = f V0 Vp := by
    intro V0 Vp Vm
    apply hFA
    intro x hx
    rcases hA_range x hx with ⟨hx0, hxk⟩
    have hval : ((x.1 : ZMod m)).val ≤ k := by
      rw [zmod_intCast_val_of_nonneg_lt hx0 (by omega)]; omega
    exact hmerge_le V0 Vp Vm Vp ((x.1 : ZMod m), (x.2 : ZMod m)) hval
  have hf_neg : ∀ V0 Vp Vm,
      F (siteReflect (periodicExtendTorus M m (merge V0 Vp Vm))) = f V0 Vm := by
    intro V0 Vp Vm
    have heq : siteReflect (periodicExtendTorus M m (merge V0 Vp Vm)) =
        periodicExtendTorus M m (merge V0 Vm Vp) := by
      funext x
      simp only [siteReflect, periodicExtendTorus, Int.cast_neg]
      exact hmerge_refl V0 Vp Vm ((x.1 : ZMod m), (x.2 : ZMod m))
    rw [heq]
    exact hf_pos V0 Vm Vp
  -- Reduce to unnormalized productHaar integral
  dsimp only
  rw [integral_torusGibbsMeasure M m hβ _]
  have hZ : 0 < torusZ M m β := torusZ_pos_local M m hβ
  have hre_mul : (((torusZ M m β : ℝ) : ℂ)⁻¹ *
      ∫ V : TorusConfig M m, ((torusBoltzmannWeight M m β V : ℝ) : ℂ) *
        (star (F (siteReflect (periodicExtendTorus M m V))) * F (periodicExtendTorus M m V))
        ∂(M.productHaar (TorusSite m))).re =
      (torusZ M m β)⁻¹ *
      (∫ V : TorusConfig M m, ((torusBoltzmannWeight M m β V : ℝ) : ℂ) *
        (star (F (siteReflect (periodicExtendTorus M m V))) * F (periodicExtendTorus M m V))
        ∂(M.productHaar (TorusSite m))).re := by
    rw [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  rw [hre_mul]
  refine mul_nonneg (inv_nonneg.mpr (le_of_lt hZ)) ?_
  -- Apply eSplit and Fubini
  let g : ({x : TorusSite m // P0 x} ⊕ ({x : TorusSite m // Ppos x} ⊕ {x : TorusSite m // Ppos x}) → M.G) → ℂ :=
    fun W =>
      let V : TorusConfig M m := fun x => W (eSplit x)
      ((torusBoltzmannWeight M m β V : ℝ) : ℂ) *
        (star (F (siteReflect (periodicExtendTorus M m V))) * F (periodicExtendTorus M m V))
  have hreidx :
      ∫ V : TorusConfig M m, ((torusBoltzmannWeight M m β V : ℝ) : ℂ) *
        (star (F (siteReflect (periodicExtendTorus M m V))) * F (periodicExtendTorus M m V))
        ∂(M.productHaar (TorusSite m)) =
      ∫ W, g W ∂(M.productHaar _) := by
    have h := integral_productHaar_comp_equiv M eSplit (fun V : TorusConfig M m =>
      ((torusBoltzmannWeight M m β V : ℝ) : ℂ) *
        (star (F (siteReflect (periodicExtendTorus M m V))) * F (periodicExtendTorus M m V)))
    exact h.symm
  rw [hreidx]
  have hg_cont : Continuous (fun p : ({x : TorusSite m // P0 x} → M.G) ×
      (({x : TorusSite m // Ppos x} → M.G) × ({x : TorusSite m // Ppos x} → M.G)) =>
      ((torusBoltzmannWeight M m β (merge p.1 p.2.1 p.2.2) : ℝ) : ℂ) *
        (star (F (siteReflect (periodicExtendTorus M m (merge p.1 p.2.1 p.2.2)))) *
          F (periodicExtendTorus M m (merge p.1 p.2.1 p.2.2)))) := by
    have h1 := (Complex.continuous_ofReal.comp ((continuous_torusBoltzmannWeight M m β).comp hmerge_cont))
    have h2 := continuous_star.comp (hF_cont.comp ((continuous_pi fun x => continuous_apply (-x.1, x.2)).comp
      ((continuous_periodicExtendTorus M m).comp hmerge_cont)))
    have h3 := hF_cont.comp ((continuous_periodicExtendTorus M m).comp hmerge_cont)
    exact h1.mul (h2.mul h3)
  let fContSite : C(LatticeConfig M.G, ℂ) := ⟨F, hF_cont⟩
  have hg_bdd : ∀ V : TorusConfig M m,
      ‖((torusBoltzmannWeight M m β V : ℝ) : ℂ) *
        (star (F (siteReflect (periodicExtendTorus M m V))) * F (periodicExtendTorus M m V))‖ ≤
        ‖fContSite‖ ^ 2 := fun V => by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
    have hW_nn : 0 ≤ torusBoltzmannWeight M m β V := Real.exp_nonneg _
    rw [abs_of_nonneg hW_nn]
    have hW1 : torusBoltzmannWeight M m β V ≤ 1 := (torusBoltzmannWeight_bounds M m hβ V).2
    have hF1 : ‖F (siteReflect (periodicExtendTorus M m V))‖ ≤ ‖fContSite‖ :=
      ContinuousMap.norm_coe_le_norm fContSite _
    have hF2 : ‖F (periodicExtendTorus M m V)‖ ≤ ‖fContSite‖ :=
      ContinuousMap.norm_coe_le_norm fContSite _
    have hmul : ‖F (siteReflect (periodicExtendTorus M m V))‖ * ‖F (periodicExtendTorus M m V)‖ ≤
        ‖fContSite‖ ^ 2 := by
      rw [sq]; exact mul_le_mul hF1 hF2 (norm_nonneg _) (norm_nonneg _)
    calc torusBoltzmannWeight M m β V *
          (‖F (siteReflect (periodicExtendTorus M m V))‖ * ‖F (periodicExtendTorus M m V)‖)
        ≤ 1 * ‖fContSite‖ ^ 2 := mul_le_mul hW1 hmul (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      _ = ‖fContSite‖ ^ 2 := one_mul _
  have hcont_outer : Continuous (fun p : ({x : TorusSite m // P0 x} → M.G) ×
      ({x : TorusSite m // Ppos x} ⊕ {x : TorusSite m // Ppos x} → M.G) =>
      g (Sum.elim p.1 p.2)) := by
    have hc : Continuous (fun p : ({x : TorusSite m // P0 x} → M.G) ×
        ({x : TorusSite m // Ppos x} ⊕ {x : TorusSite m // Ppos x} → M.G) =>
        (p.1, (fun x => p.2 (Sum.inl x), fun x => p.2 (Sum.inr x)))) :=
      continuous_fst.prodMk ((continuous_pi fun x => (continuous_apply (Sum.inl x)).comp continuous_snd).prodMk
        (continuous_pi fun x => (continuous_apply (Sum.inr x)).comp continuous_snd))
    have heq : (fun p : ({x : TorusSite m // P0 x} → M.G) ×
        ({x : TorusSite m // Ppos x} ⊕ {x : TorusSite m // Ppos x} → M.G) =>
        g (Sum.elim p.1 p.2)) =
        (fun q : ({x : TorusSite m // P0 x} → M.G) ×
          (({x : TorusSite m // Ppos x} → M.G) × ({x : TorusSite m // Ppos x} → M.G)) =>
          ((torusBoltzmannWeight M m β (merge q.1 q.2.1 q.2.2) : ℝ) : ℂ) *
            (star (F (siteReflect (periodicExtendTorus M m (merge q.1 q.2.1 q.2.2)))) *
              F (periodicExtendTorus M m (merge q.1 q.2.1 q.2.2)))) ∘
        (fun p => (p.1, (fun x => p.2 (Sum.inl x), fun x => p.2 (Sum.inr x)))) := by
      funext p; dsimp only [g, merge, Function.comp_apply]
      have hV : (fun x => Sum.elim p.1 p.2 (eSplit x)) =
          fun x => Sum.elim p.1 (Sum.elim (fun y => p.2 (Sum.inl y)) (fun y => p.2 (Sum.inr y))) (eSplit x) := by
        funext x; cases eSplit x with
        | inl _ => rfl
        | inr s => cases s <;> rfl
      rw [hV]
    rw [heq]
    exact hg_cont.comp hc
  have hint_prod1 : Integrable (fun p : ({x : TorusSite m // P0 x} → M.G) ×
      ({x : TorusSite m // Ppos x} ⊕ {x : TorusSite m // Ppos x} → M.G) => g (Sum.elim p.1 p.2))
      ((M.productHaar _).prod (M.productHaar _)) :=
    Integrable.of_bound hcont_outer.aestronglyMeasurable (‖fContSite‖ ^ 2)
      (Filter.Eventually.of_forall fun p => hg_bdd _)
  have hsplit1 := integral_productHaar_sum M g hint_prod1
  rw [hsplit1]
  let W0 : ({x : TorusSite m // P0 x} → M.G) → ℝ := fun V0 => Real.exp (-(β / 2) * E0 V0)
  let Wp : ({x : TorusSite m // P0 x} → M.G) → ({x : TorusSite m // Ppos x} → M.G) → ℝ :=
    fun V0 U => Real.exp (-(β / 2) * Epos V0 U)
  let I : ({x : TorusSite m // P0 x} → M.G) → ℂ := fun V0 =>
    ∫ U : {x : TorusSite m // Ppos x} → M.G, ((Wp V0 U : ℝ) : ℂ) * f V0 U
      ∂(M.productHaar {x : TorusSite m // Ppos x})
  have hinner_eq : ∀ V0 : {x : TorusSite m // P0 x} → M.G,
      ∫ W2 : {x : TorusSite m // Ppos x} ⊕ {x : TorusSite m // Ppos x} → M.G,
        g (Sum.elim V0 W2) ∂(M.productHaar ({x : TorusSite m // Ppos x} ⊕ {x : TorusSite m // Ppos x})) =
        ((W0 V0 : ℝ) : ℂ) * (star (I V0) * I V0) := by
    intro V0
    have hcont2 : Continuous (fun p : ({x : TorusSite m // Ppos x} → M.G) ×
        ({x : TorusSite m // Ppos x} → M.G) => g (Sum.elim V0 (Sum.elim p.1 p.2))) := by
      have hc : Continuous (fun p : ({x : TorusSite m // Ppos x} → M.G) × ({x : TorusSite m // Ppos x} → M.G) =>
          ((torusBoltzmannWeight M m β (merge V0 p.1 p.2) : ℝ) : ℂ) *
            (star (F (siteReflect (periodicExtendTorus M m (merge V0 p.1 p.2)))) *
              F (periodicExtendTorus M m (merge V0 p.1 p.2)))) :=
        Continuous.comp
          (g := fun q : ({x : TorusSite m // P0 x} → M.G) ×
            (({x : TorusSite m // Ppos x} → M.G) × ({x : TorusSite m // Ppos x} → M.G)) =>
            ((torusBoltzmannWeight M m β (merge q.1 q.2.1 q.2.2) : ℝ) : ℂ) *
              (star (F (siteReflect (periodicExtendTorus M m (merge q.1 q.2.1 q.2.2)))) *
                F (periodicExtendTorus M m (merge q.1 q.2.1 q.2.2))))
          (f := fun p => (V0, p)) hg_cont (continuous_const.prodMk continuous_id)
      exact hc
    have hint_prod2 : Integrable (fun p : ({x : TorusSite m // Ppos x} → M.G) ×
        ({x : TorusSite m // Ppos x} → M.G) => g (Sum.elim V0 (Sum.elim p.1 p.2)))
        ((M.productHaar {x : TorusSite m // Ppos x}).prod (M.productHaar {x : TorusSite m // Ppos x})) := by
      have : BorelSpace (({x : TorusSite m // Ppos x} → M.G) × ({x : TorusSite m // Ppos x} → M.G)) :=
        inferInstance
      exact Integrable.of_bound hcont2.aestronglyMeasurable (‖fContSite‖ ^ 2)
        (Filter.Eventually.of_forall fun p => hg_bdd (merge V0 p.1 p.2))
    have hsum2 := integral_productHaar_sum M
      (ι₁ := {x : TorusSite m // Ppos x}) (ι₂ := {x : TorusSite m // Ppos x})
      (fun W2 => g (Sum.elim V0 W2)) hint_prod2
    rw [hsum2]
    have hfact : ∀ Vp Vm, g (Sum.elim V0 (Sum.elim Vp Vm)) =
        ((W0 V0 : ℝ) : ℂ) * (((Wp V0 Vp : ℝ) : ℂ) * f V0 Vp) *
          (((Wp V0 Vm : ℝ) : ℂ) * star (f V0 Vm)) := by
      intro Vp Vm
      change ((torusBoltzmannWeight M m β (merge V0 Vp Vm) : ℝ) : ℂ) *
        (star (F (siteReflect (periodicExtendTorus M m (merge V0 Vp Vm)))) *
          F (periodicExtendTorus M m (merge V0 Vp Vm))) = _
      rw [hf_pos V0 Vp Vm, hf_neg V0 Vp Vm]
      have hW : torusBoltzmannWeight M m β (merge V0 Vp Vm) = W0 V0 * Wp V0 Vp * Wp V0 Vm := by
        unfold torusBoltzmannWeight
        rw [hE_split V0 Vp Vm]
        dsimp only [W0, Wp]
        rw [mul_add, mul_add, Real.exp_add, Real.exp_add]
      rw [hW, Complex.ofReal_mul, Complex.ofReal_mul]
      ring
    simp_rw [hfact, integral_const_mul, integral_mul_const]
    have hstar : ∫ Vm, ((Wp V0 Vm : ℝ) : ℂ) * star (f V0 Vm)
        ∂(M.productHaar {x : TorusSite m // Ppos x}) = star (I V0) := by
      have hintI : Integrable (fun U => ((Wp V0 U : ℝ) : ℂ) * f V0 U)
          (M.productHaar {x : TorusSite m // Ppos x}) := by
        have hdiag : Continuous (fun U : {x : TorusSite m // Ppos x} → M.G => merge V0 U U) :=
          hmerge_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_id))
        have hpair : ∀ x s : TorusSite m,
            Continuous (fun U : {x : TorusSite m // Ppos x} → M.G =>
              M.chordDist (merge V0 U U x) (merge V0 U U (x + s)) ^ 2) := fun x s =>
          ((continuous_chordDist M).comp
            (((continuous_apply x).comp hdiag).prodMk ((continuous_apply (x + s)).comp hdiag))).pow 2
        have hWp_cont : Continuous (fun U => Wp V0 U) :=
          Real.continuous_exp.comp (continuous_const.mul
            ((continuous_finsetSum _ fun x _ => hpair x (stepY m)).add
              (continuous_finsetSum _ fun x _ => hpair x (stepX m))))
        have hf_cont' : Continuous (fun U => f V0 U) :=
          hF_cont.comp ((continuous_periodicExtendTorus M m).comp hdiag)
        refine Integrable.of_bound ((Complex.continuous_ofReal.comp hWp_cont).mul hf_cont').aestronglyMeasurable
          ‖fContSite‖ (Filter.Eventually.of_forall fun U => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
        have hE_nn : 0 ≤ Epos V0 U := add_nonneg
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hWp1 : Wp V0 U ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        calc Wp V0 U * ‖f V0 U‖ ≤ 1 * ‖fContSite‖ :=
              mul_le_mul hWp1 (ContinuousMap.norm_coe_le_norm fContSite _) (norm_nonneg _) zero_le_one
          _ = ‖fContSite‖ := one_mul _
      have hcomm := ContinuousLinearMap.integral_comp_comm Complex.conjCLE.toContinuousLinearMap hintI
      change _ = Complex.conjCLE.toContinuousLinearMap (I V0)
      rw [← hcomm]
      congr 1; funext U
      change ((Wp V0 U : ℝ) : ℂ) * star (f V0 U) =
        starRingEnd ℂ (((Wp V0 U : ℝ) : ℂ) * f V0 U)
      rw [map_mul, Complex.conj_ofReal]; rfl
    rw [hstar]
    have hpull : (∫ Vp : {x : TorusSite m // Ppos x} → M.G,
        ((W0 V0 : ℝ) : ℂ) * (((Wp V0 Vp : ℝ) : ℂ) * f V0 Vp)
        ∂(M.productHaar {x : TorusSite m // Ppos x})) = ((W0 V0 : ℝ) : ℂ) * I V0 :=
      integral_const_mul _ _
    rw [hpull]
    ring
  simp_rw [hinner_eq]
  have hint_outer : Integrable (fun V0 => ((W0 V0 : ℝ) : ℂ) * (star (I V0) * I V0))
      (M.productHaar {x : TorusSite m // P0 x}) := by
    have hfun_eq : (fun V0 => ((W0 V0 : ℝ) : ℂ) * (star (I V0) * I V0)) =
        fun V0 => ∫ W2, g (Sum.elim V0 W2) ∂(M.productHaar _) :=
      funext fun V0 => (hinner_eq V0).symm
    rw [hfun_eq]
    exact hint_prod1.integral_prod_left
  have hre := ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_outer
  change 0 ≤ Complex.reCLM (∫ V0, ((W0 V0 : ℝ) : ℂ) * (star (I V0) * I V0) ∂(M.productHaar _))
  rw [← hre]
  refine integral_nonneg fun V0 => ?_
  change 0 ≤ (((W0 V0 : ℝ) : ℂ) * (star (I V0) * I V0)).re
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  exact mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)

private lemma matrix_entry_norm_le_one (M : PCMGroupRep) (g : M.G) (a b : Fin M.repDim) :
    ‖M.ρ g a b‖ ≤ 1 := by
  have hU : (M.ρ g)ᴴ * M.ρ g = 1 := M.ρ_unitary g
  have hbb : ((M.ρ g)ᴴ * M.ρ g) b b = 1 := by rw [hU]; simp
  rw [Matrix.mul_apply] at hbb
  have hre := congrArg Complex.re hbb
  rw [Complex.one_re, Complex.re_sum] at hre
  have hsingle := Finset.single_le_sum
    (f := fun k : Fin M.repDim => ((M.ρ g)ᴴ b k * M.ρ g k b).re)
    (fun k _ => by
      simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg (M.ρ g k b).re, sq_nonneg (M.ρ g k b).im])
    (Finset.mem_univ a)
  have heq : ((M.ρ g)ᴴ b a * M.ρ g a b).re = ‖M.ρ g a b‖ ^ 2 := by
    simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hsq : ‖M.ρ g a b‖ ^ 2 ≤ 1 := by linarith
  nlinarith [norm_nonneg (M.ρ g a b)]

private lemma interaction_eq_real_bilinear (M : PCMGroupRep) (u v : M.G) :
    M.interaction u v =
      ∑ a : Fin M.repDim, ∑ b : Fin M.repDim,
        ((M.ρ u a b).re * (M.ρ v a b).re + (M.ρ u a b).im * (M.ρ v a b).im) := by
  unfold PCMGroupRep.interaction frobInner
  rw [Matrix.trace, Complex.re_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  change (((M.ρ u)ᴴ * M.ρ v) b b).re = _
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma torus_bondRP_continuous (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β)
    (k : ℕ) (hk : 2 ≤ k) (A : Finset LatticeSite) (F : LocalObs M.G)
    (hF_cont : Continuous F) (hFA : SupportedOn A F)
    (hA_range : ∀ x ∈ A, 0 ≤ x.1 ∧ x.1 + 1 < (k : ℤ)) :
    have : NeZero (2 * k) := ⟨by omega⟩
    0 ≤ (∫ V : TorusConfig M (2 * k),
      star (F (siteReflect (periodicExtendTorus M (2 * k) V))) *
        F (shiftLattice 1 0 (periodicExtendTorus M (2 * k) V))
      ∂(torusGibbsMeasure M (2 * k) β)).re := by
  have : NeZero (2 * k) := ⟨by omega⟩
  set m := 2 * k
  let Hpos : TorusSite m → Prop := fun x => 1 ≤ x.1.val ∧ x.1.val ≤ k
  let _ : DecidablePred Hpos := fun x => inferInstanceAs (Decidable (1 ≤ x.1.val ∧ x.1.val ≤ k))
  let ψ : TorusSite m → TorusSite m := fun x => (1 - x.1, x.2)
  have hψ_inv : ∀ x : TorusSite m, ψ (ψ x) = x := fun x => by ext <;> simp [ψ]
  have hψ_val : ∀ x : TorusSite m,
      (ψ x).1.val = if x.1.val = 0 then 1 else if x.1.val = 1 then 0 else m + 1 - x.1.val := by
    intro x
    have hx_lt : x.1.val < m := x.1.val_lt
    by_cases h0 : x.1.val = 0
    · have hx : x.1 = 0 := by rw [← ZMod.natCast_zmod_val x.1, h0]; simp
      simp only [h0, ↓reduceIte]
      change (1 - x.1 : ZMod m).val = 1
      rw [hx, sub_zero, ← Nat.cast_one, ZMod.val_natCast_of_lt (by omega)]
    · by_cases h1 : x.1.val = 1
      · have hx : x.1 = 1 := by rw [← ZMod.natCast_zmod_val x.1, h1]; simp
        simp only [h1, ↓reduceIte]
        change (1 - x.1 : ZMod m).val = 0
        rw [hx, sub_self, ZMod.val_zero]
      · simp only [h0, h1, ↓reduceIte]
        have hcast : (1 - x.1 : ZMod m) = ((m + 1 - x.1.val : ℕ) : ZMod m) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add,
            Nat.cast_one, ZMod.natCast_zmod_val]
        change (1 - x.1 : ZMod m).val = m + 1 - x.1.val
        rw [hcast, ZMod.val_natCast_of_lt (by omega)]
  have hψ_not_Hpos : ∀ x : TorusSite m, Hpos x → ¬ Hpos (ψ x) := by
    intro x hx
    have hv := hψ_val x
    simp only [Hpos] at hx ⊢
    split_ifs at hv <;> omega
  have hψ_Hpos : ∀ x : TorusSite m, ¬ Hpos x → Hpos (ψ x) := by
    intro x hx
    have hv := hψ_val x
    have hlt : x.1.val < m := x.1.val_lt
    simp only [Hpos] at hx ⊢
    split_ifs at hv <;> omega
  let eBond : TorusSite m ≃ {x : TorusSite m // Hpos x} ⊕ {x : TorusSite m // Hpos x} :=
    { toFun := fun x => if hp : Hpos x then Sum.inl ⟨x, hp⟩ else Sum.inr ⟨ψ x, hψ_Hpos x hp⟩
      invFun := fun s => match s with
        | Sum.inl x => x.1
        | Sum.inr x => ψ x.1
      left_inv := fun x => by
        by_cases hp : Hpos x
        · simp [hp]
        · simp [hp, hψ_inv]
      right_inv := fun s => by
        rcases s with ⟨x, hp⟩ | ⟨x, hp⟩
        · simp [hp]
        · simp [hψ_not_Hpos x hp, hψ_inv] }
  let mergeB : ({x : TorusSite m // Hpos x} → M.G) →
      ({x : TorusSite m // Hpos x} → M.G) → TorusConfig M m :=
    fun Vp Vm x => Sum.elim Vp Vm (eBond x)
  have hmergeB_cont : Continuous (fun p : ({x : TorusSite m // Hpos x} → M.G) ×
      ({x : TorusSite m // Hpos x} → M.G) => mergeB p.1 p.2) := by
    refine continuous_pi fun x => ?_
    dsimp only [mergeB]
    cases eBond x with
    | inl xp => exact (continuous_apply xp).comp continuous_fst
    | inr xm => exact (continuous_apply xm).comp continuous_snd
  have hmergeB_refl : ∀ Vp Vm (x : TorusSite m), mergeB Vp Vm (ψ x) = mergeB Vm Vp x := by
    intro Vp Vm x
    dsimp only [mergeB, eBond, Equiv.coe_fn_mk]
    by_cases hp : Hpos x
    · simp [hp, hψ_not_Hpos x hp, hψ_inv]
    · simp [hp, hψ_Hpos x hp]
  have hmergeB_pos : ∀ Vp Vm Vm' (x : TorusSite m), Hpos x → mergeB Vp Vm x = mergeB Vp Vm' x := by
    intro Vp Vm Vm' x hx
    simp [mergeB, eBond, hx]
  -- Crossing index set I_cross := Bool × ZMod m × Fin M.repDim × Fin M.repDim × Bool
  let Icross := Bool × ZMod m × Fin M.repDim × Fin M.repDim × Bool
  let h1_mem : ∀ y : ZMod m, Hpos ((1 : ZMod m), y) := fun y => by
    change 1 ≤ (1 : ZMod m).val ∧ (1 : ZMod m).val ≤ k
    have hv : (1 : ZMod m).val = 1 := by
      rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega)]
    omega
  let hk_mem : ∀ y : ZMod m, Hpos ((k : ZMod m), y) := fun y => by
    change 1 ≤ (k : ZMod m).val ∧ (k : ZMod m).val ≤ k
    have hv : (k : ZMod m).val = k := ZMod.val_natCast_of_lt (by omega)
    omega
  let φ : Icross → ({x : TorusSite m // Hpos x} → M.G) → ℝ := fun ι U =>
    let site : {x : TorusSite m // Hpos x} :=
      if ι.1 then ⟨(1, ι.2.1), h1_mem ι.2.1⟩ else ⟨(k, ι.2.1), hk_mem ι.2.1⟩
    let entry : ℂ := M.ρ (U site) ι.2.2.1 ι.2.2.2.1
    if ι.2.2.2.2 then entry.im else entry.re
  have hφ_cont : ∀ ι : Icross, Continuous (φ ι) := by
    rintro ⟨b1, y, a, b, b2⟩
    let site : {x : TorusSite m // Hpos x} :=
      if b1 then ⟨(1, y), h1_mem y⟩ else ⟨(k, y), hk_mem y⟩
    have hentry : Continuous (fun U : {x : TorusSite m // Hpos x} → M.G => M.ρ (U site) a b) :=
      (continuous_apply b).comp ((continuous_apply a).comp (M.ρ_continuous.comp (continuous_apply site)))
    cases b2
    · exact Complex.continuous_re.comp hentry
    · exact Complex.continuous_im.comp hentry
  have hφ_bdd : ∀ ι U, |φ ι U| ≤ 1 := by
    rintro ⟨b1, y, a, b, b2⟩ U
    let site : {x : TorusSite m // Hpos x} :=
      if b1 then ⟨(1, y), h1_mem y⟩ else ⟨(k, y), hk_mem y⟩
    have hnorm := matrix_entry_norm_le_one M (U site) a b
    cases b2
    · exact le_trans (Complex.abs_re_le_norm _) hnorm
    · exact le_trans (Complex.abs_im_le_norm _) hnorm
  -- Interior energy E_int(U) for bonds strictly inside Hpos
  let P_hpos : TorusSite m → Prop := fun x => 1 ≤ x.1.val ∧ x.1.val < k
  let _ : DecidablePred P_hpos := fun x => inferInstanceAs (Decidable (1 ≤ x.1.val ∧ x.1.val < k))
  let E_int : ({x : TorusSite m // Hpos x} → M.G) → ℝ := fun U =>
    (∑ x ∈ Finset.univ.filter Hpos,
      M.chordDist (mergeB U U x) (mergeB U U (x + stepY m)) ^ 2) +
    (∑ x ∈ Finset.univ.filter P_hpos,
      M.chordDist (mergeB U U x) (mergeB U U (x + stepX m)) ^ 2)
  have hE_bond_split : ∀ Vp Vm,
      torusSqChordEnergy M (mergeB Vp Vm) =
        E_int Vp + E_int Vm +
        (4 * (m : ℝ) * (M.repDim : ℝ) - 2 * ∑ ι : Icross, φ ι Vm * φ ι Vp) := by
    intro Vp Vm
    unfold torusSqChordEnergy torusEdgeChord
    rw [Finset.sum_add_distrib]
    -- Vertical bonds split cleanly by Hpos vs ¬Hpos
    have hV :
        ∑ x : TorusSite m, M.chordDist (mergeB Vp Vm x) (mergeB Vp Vm (x + stepY m)) ^ 2 =
        (∑ x ∈ Finset.univ.filter Hpos, M.chordDist (mergeB Vp Vp x) (mergeB Vp Vp (x + stepY m)) ^ 2) +
        (∑ x ∈ Finset.univ.filter Hpos, M.chordDist (mergeB Vm Vm x) (mergeB Vm Vm (x + stepY m)) ^ 2) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ Hpos]
      congr 1
      · refine Finset.sum_congr rfl fun x hx => ?_
        have hxp : Hpos x := (Finset.mem_filter.mp hx).2
        have hxyp : Hpos (x + stepY m) := by simpa [Hpos, stepY] using hxp
        rw [hmergeB_pos Vp Vm Vp x hxp, hmergeB_pos Vp Vm Vp (x + stepY m) hxyp]
      · refine Finset.sum_bij (fun x _ => ψ x) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hψ_Hpos x hx
        · intro x₁ _ x₂ _ h
          have := congrArg ψ h; simpa [hψ_inv] using this
        · intro y hy
          have hyp : Hpos y := (Finset.mem_filter.mp hy).2
          refine ⟨ψ y, ?_, hψ_inv y⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hψ_not_Hpos y hyp
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hxp' := hψ_Hpos x hx
          have hxyp' : Hpos (ψ x + stepY m) := by simpa [Hpos, stepY] using hxp'
          have hstep : ψ (x + stepY m) = ψ x + stepY m := by ext <;> simp [ψ, stepY]
          rw [← hmergeB_refl Vm Vp x, ← hmergeB_refl Vm Vp (x + stepY m), hstep,
            hmergeB_pos Vm Vp Vm (ψ x) hxp', hmergeB_pos Vm Vp Vm (ψ x + stepY m) hxyp']
    -- Horizontal bonds split into: (1 ≤ x₁ < k), (k + 1 ≤ x₁), and crossing (x₁ = 0 ∨ x₁ = k)
    let P_hneg : TorusSite m → Prop := fun x => k < x.1.val
    let P_cross : TorusSite m → Prop := fun x => x.1.val = 0 ∨ x.1.val = k
    let _ : DecidablePred P_hneg := fun x => inferInstanceAs (Decidable (k < x.1.val))
    let _ : DecidablePred P_cross := fun x => inferInstanceAs (Decidable (x.1.val = 0 ∨ x.1.val = k))
    have hH :
        ∑ x : TorusSite m, M.chordDist (mergeB Vp Vm x) (mergeB Vp Vm (x + stepX m)) ^ 2 =
        (∑ x ∈ Finset.univ.filter P_hpos, M.chordDist (mergeB Vp Vp x) (mergeB Vp Vp (x + stepX m)) ^ 2) +
        (∑ x ∈ Finset.univ.filter P_hpos, M.chordDist (mergeB Vm Vm x) (mergeB Vm Vm (x + stepX m)) ^ 2) +
        (4 * (m : ℝ) * (M.repDim : ℝ) - 2 * ∑ ι : Icross, φ ι Vm * φ ι Vp) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P_hpos,
        ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun x => ¬ P_hpos x) P_hneg,
        ← add_assoc]
      have hflt_neg : (Finset.univ.filter fun x => ¬ P_hpos x).filter P_hneg =
          Finset.univ.filter P_hneg := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P_hpos, P_hneg]
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨by omega, h⟩
      have hflt_cross : (Finset.univ.filter fun x => ¬ P_hpos x).filter (fun x => ¬ P_hneg x) =
          Finset.univ.filter P_cross := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P_hpos, P_hneg, P_cross]
        omega
      rw [hflt_neg, hflt_cross]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun x hx => ?_
          have hxp : P_hpos x := (Finset.mem_filter.mp hx).2
          have hx1 : Hpos x := ⟨hxp.1, le_of_lt hxp.2⟩
          have hx2 : Hpos (x + stepX m) := by
            have hcast : (x + stepX m).1 = ((x.1.val + 1 : ℕ) : ZMod m) := by
              change x.1 + 1 = _; rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
            change 1 ≤ (x + stepX m).1.val ∧ (x + stepX m).1.val ≤ k
            rw [hcast, ZMod.val_natCast_of_lt (by omega)]; omega
          rw [hmergeB_pos Vp Vm Vp x hx1, hmergeB_pos Vp Vm Vp (x + stepX m) hx2]
        · refine Finset.sum_bij (fun x _ => (-x.1, x.2)) ?_ ?_ ?_ ?_
          · intro x hx
            have hxn : k < x.1.val := (Finset.mem_filter.mp hx).2
            have hlt : x.1.val < m := x.1.val_lt
            have hval : (-x.1).val = m - x.1.val := zmod_neg_val x.1 (by omega)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, P_hpos, hval]; omega
          · intro x₁ _ x₂ _ h
            have h1 := congrArg Prod.fst h
            have h2 := congrArg Prod.snd h
            dsimp only at h1 h2
            ext
            · exact neg_inj.mp h1
            · exact h2
          · intro y hy
            have hyp : P_hpos y := (Finset.mem_filter.mp hy).2
            have hval : (-y.1).val = m - y.1.val := zmod_neg_val y.1 (by omega)
            refine ⟨(-y.1, y.2), ?_, by ext <;> simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, P_hneg, hval]; omega
          · intro x hx
            have hxn : k < x.1.val := (Finset.mem_filter.mp hx).2
            have hlt : x.1.val < m := x.1.val_lt
            set y : TorusSite m := (-x.1, x.2)
            have hyp : P_hpos y := by
              have hval : (-x.1).val = m - x.1.val := zmod_neg_val x.1 (by omega)
              change 1 ≤ (-x.1).val ∧ (-x.1).val < k; rw [hval]; omega
            have hy1 : Hpos y := ⟨hyp.1, le_of_lt hyp.2⟩
            have hy2 : Hpos (y + stepX m) := by
              have hcast : (y + stepX m).1 = ((y.1.val + 1 : ℕ) : ZMod m) := by
                change y.1 + 1 = _; rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
              change 1 ≤ (y + stepX m).1.val ∧ (y + stepX m).1.val ≤ k
              rw [hcast, ZMod.val_natCast_of_lt (by omega)]; omega
            have heq1 : ψ y = x + stepX m := by ext <;> simp [ψ, y, stepX, add_comm]
            have heq2 : ψ (y + stepX m) = x := by
              ext
              · change 1 - (-x.1 + 1) = x.1; ring
              · simp [ψ, y, stepX]
            rw [← heq1, ← heq2, hmergeB_refl Vp Vm (y + stepX m), hmergeB_refl Vp Vm y,
              chordDist_symm, hmergeB_pos Vm Vp Vm y hy1, hmergeB_pos Vm Vp Vm (y + stepX m) hy2]
      · -- Crossing sum over x₁ = 0 and x₁ = k
        have hcross_eq :
            ∑ x ∈ Finset.univ.filter P_cross,
              M.chordDist (mergeB Vp Vm x) (mergeB Vp Vm (x + stepX m)) ^ 2 =
            ∑ y : ZMod m,
              (M.chordDist (Vm ⟨(1, y), h1_mem y⟩) (Vp ⟨(1, y), h1_mem y⟩) ^ 2 +
               M.chordDist (Vp ⟨(k, y), hk_mem y⟩) (Vm ⟨(k, y), hk_mem y⟩) ^ 2) := by
          let f0 : ZMod m → TorusSite m := fun y => (0, y)
          let fk : ZMod m → TorusSite m := fun y => ((k : ZMod m), y)
          have hdisj : Disjoint (Finset.univ.image f0) (Finset.univ.image fk) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            rcases Finset.mem_image.mp hx1 with ⟨y1, _, rfl⟩
            rcases Finset.mem_image.mp hx2 with ⟨y2, _, heq⟩
            have h1 := congrArg (fun p : TorusSite m => p.1.val) heq
            dsimp only [f0, fk] at h1
            have hk_val : ((k : ZMod m)).val = k := ZMod.val_natCast_of_lt (by omega)
            rw [ZMod.val_zero, hk_val] at h1
            omega
          have hunion : Finset.univ.filter P_cross =
              (Finset.univ.image f0) ∪ (Finset.univ.image fk) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, P_cross, Finset.mem_union,
              Finset.mem_image, f0, fk]
            constructor
            · rintro (h0 | hk0)
              · left; refine ⟨x.2, ?_⟩
                ext
                · rw [← ZMod.natCast_zmod_val x.1, h0]; simp
                · rfl
              · right; refine ⟨x.2, ?_⟩
                ext
                · rw [← ZMod.natCast_zmod_val x.1, hk0]
                · rfl
            · rintro (⟨y, rfl⟩ | ⟨y, rfl⟩)
              · left; simp
              · right; exact ZMod.val_natCast_of_lt (by omega)
          rw [hunion, Finset.sum_union hdisj,
            Finset.sum_image (fun y₁ _ y₂ _ h => congrArg Prod.snd h),
            Finset.sum_image (fun y₁ _ y₂ _ h => congrArg Prod.snd h),
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          have h0_eq : mergeB Vp Vm (0, y) = Vm ⟨(1, y), h1_mem y⟩ := by
            have h0n : ¬ Hpos (0, y) := by simp [Hpos]
            have hψ0 : ψ (0, y) = (1, y) := by ext <;> simp [ψ]
            simp only [mergeB, eBond, Equiv.coe_fn_mk, h0n, ↓reduceDIte, Sum.elim_inr]
            congr 1; exact Subtype.ext hψ0
          have h01_eq : mergeB Vp Vm ((0, y) + stepX m) = Vp ⟨(1, y), h1_mem y⟩ := by
            have hstep : (0, y) + stepX m = (1, y) := by ext <;> simp [stepX]
            rw [hstep]
            simp only [mergeB, eBond, Equiv.coe_fn_mk, h1_mem y, ↓reduceDIte, Sum.elim_inl]
          have hk_eq : mergeB Vp Vm ((k : ZMod m), y) = Vp ⟨(k, y), hk_mem y⟩ := by
            simp only [mergeB, eBond, Equiv.coe_fn_mk, hk_mem y, ↓reduceDIte, Sum.elim_inl]
          have hk1_eq : mergeB Vp Vm (((k : ZMod m), y) + stepX m) = Vm ⟨(k, y), hk_mem y⟩ := by
            have hkn : ¬ Hpos (((k : ZMod m), y) + stepX m) := by
              have hcast : (((k : ZMod m), y) + stepX m).1 = ((k + 1 : ℕ) : ZMod m) := by
                change (k : ZMod m) + 1 = _; norm_cast
              change ¬ (1 ≤ _ ∧ _ ≤ k)
              rw [hcast, ZMod.val_natCast_of_lt (by omega)]; omega
            have hψk : ψ (((k : ZMod m), y) + stepX m) = ((k : ZMod m), y) := by
              ext
              · change 1 - ((k : ZMod m) + 1) = (k : ZMod m)
                have h2k : ((2 * k : ℕ) : ZMod m) = 0 := ZMod.natCast_self m
                have hsum : (k : ZMod m) + (k : ZMod m) = 0 := by
                  rw [← two_mul]; exact_mod_cast h2k
                have hneg : -(k : ZMod m) = (k : ZMod m) :=
                  neg_eq_iff_add_eq_zero.mpr hsum
                calc 1 - ((k : ZMod m) + 1) = -(k : ZMod m) := by ring
                  _ = (k : ZMod m) := hneg
              · simp [ψ, stepX]
            simp only [mergeB, eBond, Equiv.coe_fn_mk, hkn, ↓reduceDIte, Sum.elim_inr]
            congr 1; exact Subtype.ext hψk
          dsimp only [f0, fk]
          rw [h0_eq, h01_eq, hk_eq, hk1_eq]
        rw [hcross_eq]
        -- Convert chordDist^2 to interaction and match ∑_{ι : Icross} φ ι Vm * φ ι Vp
        have hsum_I : ∑ ι : Icross, φ ι Vm * φ ι Vp =
            ∑ y : ZMod m,
              (M.interaction (Vm ⟨(1, y), h1_mem y⟩) (Vp ⟨(1, y), h1_mem y⟩) +
               M.interaction (Vp ⟨(k, y), hk_mem y⟩) (Vm ⟨(k, y), hk_mem y⟩)) := by
          dsimp only [Icross]
          simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [interaction_eq_real_bilinear, interaction_eq_real_bilinear]
          congr 1
          · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
              change (M.ρ (Vm ⟨(1, y), h1_mem y⟩) a b).im * (M.ρ (Vp ⟨(1, y), h1_mem y⟩) a b).im +
                (M.ρ (Vm ⟨(1, y), h1_mem y⟩) a b).re * (M.ρ (Vp ⟨(1, y), h1_mem y⟩) a b).re = _
              ring
          · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
              change (M.ρ (Vm ⟨(k, y), hk_mem y⟩) a b).im * (M.ρ (Vp ⟨(k, y), hk_mem y⟩) a b).im +
                (M.ρ (Vm ⟨(k, y), hk_mem y⟩) a b).re * (M.ρ (Vp ⟨(k, y), hk_mem y⟩) a b).re = _
              ring
        rw [hsum_I]
        simp_rw [chordDist_sq_eq_interaction]
        have hcard : ∑ _y : ZMod m, (4 * (M.repDim : ℝ)) = 4 * (m : ℝ) * (M.repDim : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring
        rw [← hcard, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
    rw [hV, hH]
    dsimp only [E_int]
    ring
  -- Observable factorization
  let f : ({x : TorusSite m // Hpos x} → M.G) → ℂ :=
    fun U => F (shiftLattice 1 0 (periodicExtendTorus M m (mergeB U U)))
  have hf_pos : ∀ Vp Vm,
      F (shiftLattice 1 0 (periodicExtendTorus M m (mergeB Vp Vm))) = f Vp := by
    intro Vp Vm
    apply hFA
    intro x hx
    rcases hA_range x hx with ⟨hx0, hxk⟩
    have hx1 : Hpos (((x.1 + 1 : ℤ) : ZMod m), ((x.2 + 0 : ℤ) : ZMod m)) := by
      change 1 ≤ ((x.1 + 1 : ℤ) : ZMod m).val ∧ ((x.1 + 1 : ℤ) : ZMod m).val ≤ k
      rw [zmod_intCast_val_of_nonneg_lt (by omega) (by omega)]; omega
    exact hmergeB_pos Vp Vm Vp _ hx1
  have hf_neg : ∀ Vp Vm,
      F (siteReflect (periodicExtendTorus M m (mergeB Vp Vm))) = f Vm := by
    intro Vp Vm
    apply hFA
    intro x hx
    rcases hA_range x hx with ⟨hx0, hxk⟩
    have hx1 : Hpos (((x.1 + 1 : ℤ) : ZMod m), ((x.2 + 0 : ℤ) : ZMod m)) := by
      change 1 ≤ ((x.1 + 1 : ℤ) : ZMod m).val ∧ ((x.1 + 1 : ℤ) : ZMod m).val ≤ k
      rw [zmod_intCast_val_of_nonneg_lt (by omega) (by omega)]; omega
    have hψ_eq : ψ (((x.1 + 1 : ℤ) : ZMod m), ((x.2 + 0 : ℤ) : ZMod m)) =
        (((-x.1 : ℤ) : ZMod m), ((x.2 : ℤ) : ZMod m)) := by
      ext
      · change 1 - ((x.1 + 1 : ℤ) : ZMod m) = ((-x.1 : ℤ) : ZMod m)
        push_cast; ring
      · simp [ψ]
    change mergeB Vp Vm (((-x.1 : ℤ) : ZMod m), ((x.2 : ℤ) : ZMod m)) =
      mergeB Vm Vm (((x.1 + 1 : ℤ) : ZMod m), ((x.2 + 0 : ℤ) : ZMod m))
    rw [← hψ_eq, hmergeB_refl Vp Vm _, hmergeB_pos Vm Vp Vm _ hx1]
  -- Reduce to unnormalized productHaar integral
  dsimp only
  rw [integral_torusGibbsMeasure M m hβ _]
  have hZ : 0 < torusZ M m β := torusZ_pos_local M m hβ
  have hre_mul : (((torusZ M m β : ℝ) : ℂ)⁻¹ *
      ∫ V : TorusConfig M m, ((torusBoltzmannWeight M m β V : ℝ) : ℂ) *
        (star (F (siteReflect (periodicExtendTorus M m V))) *
          F (shiftLattice 1 0 (periodicExtendTorus M m V)))
        ∂(M.productHaar (TorusSite m))).re =
      (torusZ M m β)⁻¹ *
      (∫ V : TorusConfig M m, ((torusBoltzmannWeight M m β V : ℝ) : ℂ) *
        (star (F (siteReflect (periodicExtendTorus M m V))) *
          F (shiftLattice 1 0 (periodicExtendTorus M m V)))
        ∂(M.productHaar (TorusSite m))).re := by
    rw [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  rw [hre_mul]
  refine mul_nonneg (inv_nonneg.mpr (le_of_lt hZ)) ?_
  -- Reindex by eBond and move to product measure (productHaar Hpos).prod (productHaar Hpos)
  let W_int : ({x : TorusSite m // Hpos x} → M.G) → ℝ := fun U => Real.exp (-(β / 2) * E_int U)
  have hW_int_cont : Continuous W_int := by
    dsimp only [W_int, E_int]
    refine Real.continuous_exp.comp (continuous_const.mul (Continuous.add ?_ ?_))
    · exact continuous_finsetSum _ fun x _ =>
        ((continuous_chordDist M).comp
          (((continuous_apply x).comp (hmergeB_cont.comp (continuous_id.prodMk continuous_id))).prodMk
           ((continuous_apply (x + stepY m)).comp (hmergeB_cont.comp (continuous_id.prodMk continuous_id))))).pow 2
    · exact continuous_finsetSum _ fun x _ =>
        ((continuous_chordDist M).comp
          (((continuous_apply x).comp (hmergeB_cont.comp (continuous_id.prodMk continuous_id))).prodMk
           ((continuous_apply (x + stepX m)).comp (hmergeB_cont.comp (continuous_id.prodMk continuous_id))))).pow 2
  have hf_cont : Continuous f := by
    have hshift_cont : Continuous (shiftLattice (G := M.G) 1 0) :=
      continuous_pi fun x : LatticeSite => continuous_apply (x.1 + 1, x.2 + 0)
    exact hF_cont.comp (hshift_cont.comp
      ((continuous_periodicExtendTorus M m).comp (hmergeB_cont.comp (continuous_id.prodMk continuous_id))))
  set C0 : ℝ := Real.exp (-2 * β * (m : ℝ) * (M.repDim : ℝ))
  have hC0_pos : 0 < C0 := Real.exp_pos _
  let μP := (M.productHaar {x : TorusSite m // Hpos x}).prod (M.productHaar {x : TorusSite m // Hpos x})
  have hmp_sum : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : {x : TorusSite m // Hpos x} ⊕ {x : TorusSite m // Hpos x} => M.G))
      (M.productHaar _) μP :=
    measurePreserving_sumPiEquivProdPi (fun _ => M.haarProb)
  have hprod_eq :
      ∫ V : TorusConfig M m, ((torusBoltzmannWeight M m β V : ℝ) : ℂ) *
        (star (F (siteReflect (periodicExtendTorus M m V))) *
          F (shiftLattice 1 0 (periodicExtendTorus M m V)))
        ∂(M.productHaar (TorusSite m)) =
      ((C0 : ℝ) : ℂ) *
        ∫ p : ({x : TorusSite m // Hpos x} → M.G) × ({x : TorusSite m // Hpos x} → M.G),
          (((Real.exp (β * ∑ ι : Icross, φ ι p.2 * φ ι p.1) : ℝ) : ℂ) *
            (((W_int p.2 : ℝ) : ℂ) * star (f p.2)) *
            (((W_int p.1 : ℝ) : ℂ) * f p.1)) ∂μP := by
    have h1 := integral_productHaar_comp_equiv M eBond (fun V : TorusConfig M m =>
      ((torusBoltzmannWeight M m β V : ℝ) : ℂ) *
        (star (F (siteReflect (periodicExtendTorus M m V))) *
          F (shiftLattice 1 0 (periodicExtendTorus M m V))))
    rw [← h1]
    have h2 := hmp_sum.integral_comp' (fun p : ({x : TorusSite m // Hpos x} → M.G) ×
        ({x : TorusSite m // Hpos x} → M.G) =>
      ((torusBoltzmannWeight M m β (mergeB p.1 p.2) : ℝ) : ℂ) *
        (star (F (siteReflect (periodicExtendTorus M m (mergeB p.1 p.2)))) *
          F (shiftLattice 1 0 (periodicExtendTorus M m (mergeB p.1 p.2)))))
    have hfun : (fun W : {x : TorusSite m // Hpos x} ⊕ {x : TorusSite m // Hpos x} → M.G =>
        ((torusBoltzmannWeight M m β (fun i => W (eBond i)) : ℝ) : ℂ) *
          (star (F (siteReflect (periodicExtendTorus M m (fun i => W (eBond i))))) *
            F (shiftLattice 1 0 (periodicExtendTorus M m (fun i => W (eBond i)))))) =
        fun W =>
          (fun p : ({x : TorusSite m // Hpos x} → M.G) × ({x : TorusSite m // Hpos x} → M.G) =>
            ((torusBoltzmannWeight M m β (mergeB p.1 p.2) : ℝ) : ℂ) *
              (star (F (siteReflect (periodicExtendTorus M m (mergeB p.1 p.2)))) *
                F (shiftLattice 1 0 (periodicExtendTorus M m (mergeB p.1 p.2)))))
            (MeasurableEquiv.sumPiEquivProdPi _ W) := by
      funext W
      have hW : (fun i => W (eBond i)) = mergeB (fun x => W (Sum.inl x)) (fun x => W (Sum.inr x)) := by
        funext x; dsimp only [mergeB]; cases eBond x <;> rfl
      rw [hW]; rfl
    rw [hfun, h2, ← integral_const_mul]
    congr 1; funext p
    rw [hf_pos p.1 p.2, hf_neg p.1 p.2]
    have hW : torusBoltzmannWeight M m β (mergeB p.1 p.2) =
        C0 * W_int p.1 * W_int p.2 * Real.exp (β * ∑ ι : Icross, φ ι p.2 * φ ι p.1) := by
      unfold torusBoltzmannWeight
      rw [hE_bond_split p.1 p.2]
      dsimp only [C0, W_int]
      have harg : -(β / 2) * (E_int p.1 + E_int p.2 +
            (4 * (m : ℝ) * (M.repDim : ℝ) - 2 * ∑ ι : Icross, φ ι p.2 * φ ι p.1)) =
          (-2 * β * (m : ℝ) * (M.repDim : ℝ)) + (-(β / 2) * E_int p.1) +
            (-(β / 2) * E_int p.2) + (β * ∑ ι : Icross, φ ι p.2 * φ ι p.1) := by ring
      rw [harg, Real.exp_add, Real.exp_add, Real.exp_add]
    rw [hW, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul]
    ring
  rw [hprod_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine mul_nonneg (le_of_lt hC0_pos) ?_
  -- Expand exp(β * ∑ φ_ι(V_-) φ_ι(V_+)) as power series and swap ∫ and ∑'
  let term : ℕ → ({x : TorusSite m // Hpos x} → M.G) × ({x : TorusSite m // Hpos x} → M.G) → ℂ :=
    fun n p =>
      (((β ^ n / (Nat.factorial n : ℝ)) * (∑ ι : Icross, φ ι p.2 * φ ι p.1) ^ n : ℝ) : ℂ) *
        (((W_int p.2 : ℝ) : ℂ) * star (f p.2)) * (((W_int p.1 : ℝ) : ℂ) * f p.1)
  have htsum_pt : ∀ p,
      (((Real.exp (β * ∑ ι : Icross, φ ι p.2 * φ ι p.1) : ℝ) : ℂ) *
        (((W_int p.2 : ℝ) : ℂ) * star (f p.2)) * (((W_int p.1 : ℝ) : ℂ) * f p.1)) =
      ∑' n : ℕ, term n p := by
    intro p
    have hexp : Real.exp (β * ∑ ι : Icross, φ ι p.2 * φ ι p.1) =
        ∑' n : ℕ, (β ^ n / (Nat.factorial n : ℝ)) * (∑ ι : Icross, φ ι p.2 * φ ι p.1) ^ n := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      refine tsum_congr fun n => ?_
      rw [mul_pow]; ring
    have hsummR : Summable (fun n : ℕ =>
        (β ^ n / (Nat.factorial n : ℝ)) * (∑ ι : Icross, φ ι p.2 * φ ι p.1) ^ n) := by
      have h := Real.summable_pow_div_factorial (β * ∑ ι : Icross, φ ι p.2 * φ ι p.1)
      refine h.congr fun n => ?_; rw [mul_pow]; ring
    rw [hexp, Complex.ofReal_tsum]
    rw [← tsum_mul_right, ← tsum_mul_right]
  have hterm_cont : ∀ n, Continuous (term n) := by
    intro n
    dsimp only [term]
    have hs : Continuous (fun p : ({x : TorusSite m // Hpos x} → M.G) ×
        ({x : TorusSite m // Hpos x} → M.G) => ∑ ι : Icross, φ ι p.2 * φ ι p.1) :=
      continuous_finsetSum Finset.univ fun ι _ =>
        ((hφ_cont ι).comp continuous_snd).mul ((hφ_cont ι).comp continuous_fst)
    have h1 : Continuous (fun p : ({x : TorusSite m // Hpos x} → M.G) ×
        ({x : TorusSite m // Hpos x} → M.G) =>
        (((β ^ n / (Nat.factorial n : ℝ)) * (∑ ι : Icross, φ ι p.2 * φ ι p.1) ^ n : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((continuous_const : Continuous (fun _ : ({x : TorusSite m // Hpos x} → M.G) ×
          ({x : TorusSite m // Hpos x} → M.G) => β ^ n / (Nat.factorial n : ℝ))).mul (hs.pow n))
    have h2 : Continuous (fun p : ({x : TorusSite m // Hpos x} → M.G) ×
        ({x : TorusSite m // Hpos x} → M.G) => (((W_int p.2 : ℝ) : ℂ) * star (f p.2))) :=
      (Complex.continuous_ofReal.comp (hW_int_cont.comp continuous_snd)).mul
        (continuous_star.comp (hf_cont.comp continuous_snd))
    have h3 : Continuous (fun p : ({x : TorusSite m // Hpos x} → M.G) ×
        ({x : TorusSite m // Hpos x} → M.G) => (((W_int p.1 : ℝ) : ℂ) * f p.1)) :=
      (Complex.continuous_ofReal.comp (hW_int_cont.comp continuous_fst)).mul
        (hf_cont.comp continuous_fst)
    exact (h1.mul h2).mul h3
  have hterm_int : ∀ n, Integrable (term n) μP := fun n =>
    (hterm_cont n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- Uniform bound on ‖term n p‖ for dominated convergence
  let fCont : C({x : TorusSite m // Hpos x} → M.G, ℂ) := ⟨f, hf_cont⟩
  let WCont : C({x : TorusSite m // Hpos x} → M.G, ℝ) := ⟨W_int, hW_int_cont⟩
  set M0 : ℝ := (‖WCont‖ * ‖fCont‖) ^ 2
  set K : ℝ := (Fintype.card Icross : ℝ)
  have hterm_norm_le : ∀ n p, ‖term n p‖ ≤ M0 * ((β * K) ^ n / (Nat.factorial n : ℝ)) := by
    intro n p
    dsimp only [term]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, norm_star]
    have hsum_le : |∑ ι : Icross, φ ι p.2 * φ ι p.1| ≤ K := by
      calc |∑ ι : Icross, φ ι p.2 * φ ι p.1|
          ≤ ∑ ι : Icross, |φ ι p.2 * φ ι p.1| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ι : Icross, (1 : ℝ) := by
            refine Finset.sum_le_sum fun ι _ => ?_
            rw [abs_mul]
            have h1 := hφ_bdd ι p.2
            have h2 := hφ_bdd ι p.1
            nlinarith [abs_nonneg (φ ι p.2), abs_nonneg (φ ι p.1)]
        _ = K := by simp [K]
    have hpow_le : |(β ^ n / (Nat.factorial n : ℝ)) * (∑ ι : Icross, φ ι p.2 * φ ι p.1) ^ n| ≤
        (β * K) ^ n / (Nat.factorial n : ℝ) := by
      rw [abs_mul, abs_pow, abs_of_nonneg (div_nonneg (pow_nonneg hβ n) (Nat.cast_nonneg _)),
        mul_pow, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hsum_le n) (pow_nonneg hβ n))
        (Nat.cast_nonneg _)
    have hW1 : ‖W_int p.1‖ ≤ ‖WCont‖ := ContinuousMap.norm_coe_le_norm WCont p.1
    have hW2 : ‖W_int p.2‖ ≤ ‖WCont‖ := ContinuousMap.norm_coe_le_norm WCont p.2
    have hf1 : ‖f p.1‖ ≤ ‖fCont‖ := ContinuousMap.norm_coe_le_norm fCont p.1
    have hf2 : ‖f p.2‖ ≤ ‖fCont‖ := ContinuousMap.norm_coe_le_norm fCont p.2
    have hprod_le : ‖W_int p.2‖ * ‖f p.2‖ * (‖W_int p.1‖ * ‖f p.1‖) ≤ M0 := by
      dsimp only [M0]
      have hA : ‖W_int p.2‖ * ‖f p.2‖ ≤ ‖WCont‖ * ‖fCont‖ :=
        mul_le_mul hW2 hf2 (norm_nonneg _) (norm_nonneg _)
      have hB : ‖W_int p.1‖ * ‖f p.1‖ ≤ ‖WCont‖ * ‖fCont‖ :=
        mul_le_mul hW1 hf1 (norm_nonneg _) (norm_nonneg _)
      have hnnA : 0 ≤ ‖W_int p.2‖ * ‖f p.2‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hnnB : 0 ≤ ‖W_int p.1‖ * ‖f p.1‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      nlinarith
    have hnorm_eq : ‖(β ^ n / (Nat.factorial n : ℝ)) * (∑ ι : Icross, φ ι p.2 * φ ι p.1) ^ n‖ =
        |(β ^ n / (Nat.factorial n : ℝ)) * (∑ ι : Icross, φ ι p.2 * φ ι p.1) ^ n| :=
      Real.norm_eq_abs _
    rw [hnorm_eq]
    have hW2f : ‖W_int p.2‖ * ‖f p.2‖ ≥ 0 := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hW1f : ‖W_int p.1‖ * ‖f p.1‖ ≥ 0 := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hM0_nn : 0 ≤ M0 := sq_nonneg _
    calc |(β ^ n / (Nat.factorial n : ℝ)) * (∑ ι : Icross, φ ι p.2 * φ ι p.1) ^ n| *
          (‖W_int p.2‖ * ‖f p.2‖) * (‖W_int p.1‖ * ‖f p.1‖)
        = |(β ^ n / (Nat.factorial n : ℝ)) * (∑ ι : Icross, φ ι p.2 * φ ι p.1) ^ n| *
          (‖W_int p.2‖ * ‖f p.2‖ * (‖W_int p.1‖ * ‖f p.1‖)) := by ring
      _ ≤ ((β * K) ^ n / (Nat.factorial n : ℝ)) * M0 :=
          mul_le_mul hpow_le hprod_le (mul_nonneg hW2f hW1f)
            (div_nonneg (pow_nonneg (mul_nonneg hβ (Nat.cast_nonneg _)) n) (Nat.cast_nonneg _))
      _ = M0 * ((β * K) ^ n / (Nat.factorial n : ℝ)) := mul_comm _ _
  have hsumm_int_norm : Summable (fun n : ℕ => ∫ p, ‖term n p‖ ∂μP) := by
    refine Summable.of_nonneg_of_le
      (fun n => integral_nonneg fun p => norm_nonneg _)
      (fun n => ?_)
      ((Real.summable_pow_div_factorial (β * K)).mul_left M0)
    have hle := integral_mono (hterm_int n).norm (integrable_const _) (hterm_norm_le n)
    simpa [μP] using hle
  have hswap : ∫ p, (((Real.exp (β * ∑ ι : Icross, φ ι p.2 * φ ι p.1) : ℝ) : ℂ) *
        (((W_int p.2 : ℝ) : ℂ) * star (f p.2)) * (((W_int p.1 : ℝ) : ℂ) * f p.1)) ∂μP =
      ∑' n : ℕ, ∫ p, term n p ∂μP := by
    simp_rw [htsum_pt]
    exact (integral_tsum_of_summable_integral_norm hterm_int hsumm_int_norm).symm
  rw [hswap]
  have hsumm_intC : Summable (fun n : ℕ => ∫ p, term n p ∂μP) :=
    Summable.of_norm_bounded hsumm_int_norm (fun n => norm_integral_le_integral_norm _)
  have hre_tsum : (∑' n : ℕ, ∫ p, term n p ∂μP).re = ∑' n : ℕ, (∫ p, term n p ∂μP).re :=
    (Complex.reCLM.hasSum hsumm_intC.hasSum).tsum_eq.symm
  rw [hre_tsum]
  refine tsum_nonneg fun n => ?_
  -- Expand (∑ ι, φ ι p.2 * φ ι p.1)^n = ∑ t : Fin n → Icross, (∏ r, φ (t r) p.2) * (∏ r, φ (t r) p.1)
  have hterm_expand : ∀ p, term n p =
      ((β ^ n / (Nat.factorial n : ℝ) : ℝ) : ℂ) *
        ∑ t : Fin n → Icross,
          ((((∏ r : Fin n, φ (t r) p.2) * W_int p.2 : ℝ) : ℂ) * star (f p.2)) *
          ((((∏ r : Fin n, φ (t r) p.1) * W_int p.1 : ℝ) : ℂ) * f p.1) := by
    intro p
    dsimp only [term]
    have hpow : (∑ ι : Icross, φ ι p.2 * φ ι p.1) ^ n =
        ∑ t : Fin n → Icross, (∏ r : Fin n, φ (t r) p.2) * (∏ r : Fin n, φ (t r) p.1) := by
      rw [Fintype.sum_pow]
      refine Finset.sum_congr rfl fun t _ => Finset.prod_mul_distrib
    rw [hpow, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Complex.ofReal_mul]
    ring
  simp_rw [hterm_expand]
  rw [integral_const_mul, integral_finsetSum]
  · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    refine mul_nonneg (div_nonneg (pow_nonneg hβ n) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun t _ => ?_)
    -- By Fubini on μP, each summand equals star(J t) * J t
    let J : ({x : TorusSite m // Hpos x} → M.G) → ℂ := fun U =>
      (((∏ r : Fin n, φ (t r) U) * W_int U : ℝ) : ℂ) * f U
    have hJ_cont : Continuous J :=
      (Complex.continuous_ofReal.comp
        ((continuous_finsetProd Finset.univ fun r _ => hφ_cont (t r)).mul hW_int_cont)).mul hf_cont
    have hJ_int : Integrable J (M.productHaar {x : TorusSite m // Hpos x}) :=
      hJ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hprod_int : Integrable (fun p : ({x : TorusSite m // Hpos x} → M.G) ×
        ({x : TorusSite m // Hpos x} → M.G) => star (J p.2) * J p.1) μP :=
      ((continuous_star.comp (hJ_cont.comp continuous_snd)).mul
        (hJ_cont.comp continuous_fst)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hfun_J : (fun p : ({x : TorusSite m // Hpos x} → M.G) ×
        ({x : TorusSite m // Hpos x} → M.G) =>
        ((((∏ r : Fin n, φ (t r) p.2) * W_int p.2 : ℝ) : ℂ) * star (f p.2)) *
          ((((∏ r : Fin n, φ (t r) p.1) * W_int p.1 : ℝ) : ℂ) * f p.1)) =
        fun p => star (J p.2) * J p.1 := by
      funext p
      dsimp only [J]
      rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [hfun_J, integral_prod _ hprod_int]
    simp_rw [integral_mul_const, integral_const_mul]
    have hstar_J : ∫ U, star (J U) ∂(M.productHaar {x : TorusSite m // Hpos x}) =
        star (∫ U, J U ∂(M.productHaar {x : TorusSite m // Hpos x})) := by
      have hcomm := ContinuousLinearMap.integral_comp_comm Complex.conjCLE.toContinuousLinearMap hJ_int
      exact hcomm
    rw [hstar_J, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  · intro t _
    have hcont_t : Continuous (fun p : ({x : TorusSite m // Hpos x} → M.G) ×
        ({x : TorusSite m // Hpos x} → M.G) =>
        ((((∏ r : Fin n, φ (t r) p.2) * W_int p.2 : ℝ) : ℂ) * star (f p.2)) *
          ((((∏ r : Fin n, φ (t r) p.1) * W_int p.1 : ℝ) : ℂ) * f p.1)) := by
      have h1 : Continuous (fun p : ({x : TorusSite m // Hpos x} → M.G) ×
          ({x : TorusSite m // Hpos x} → M.G) =>
          (((∏ r : Fin n, φ (t r) p.2) * W_int p.2 : ℝ) : ℂ) * star (f p.2)) :=
        (Complex.continuous_ofReal.comp
          ((continuous_finsetProd Finset.univ fun r _ => (hφ_cont (t r)).comp continuous_snd).mul
            (hW_int_cont.comp continuous_snd))).mul (continuous_star.comp (hf_cont.comp continuous_snd))
      have h2 : Continuous (fun p : ({x : TorusSite m // Hpos x} → M.G) ×
          ({x : TorusSite m // Hpos x} → M.G) =>
          (((∏ r : Fin n, φ (t r) p.1) * W_int p.1 : ℝ) : ℂ) * f p.1) :=
        (Complex.continuous_ofReal.comp
          ((continuous_finsetProd Finset.univ fun r _ => (hφ_cont (t r)).comp continuous_fst).mul
            (hW_int_cont.comp continuous_fst))).mul (hf_cont.comp continuous_fst)
      exact h1.mul h2
    exact hcont_t.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Passage from continuous `PosObs` to arbitrary bounded measurable `PosObs` for `siteRP` & `bondRP`. -/
private lemma rp_of_evenSquareSubseqLimit (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β)
    {μ : Measure (LatticeConfig M.G)} [IsProbabilityMeasure μ]
    (hlim : IsEvenSquareSubseqLimit M β μ)
    (htrans : IsTranslationInvariant M μ)
    (hrefl : Measure.map siteReflect μ = μ) :
    (∀ F : PosObs M, 0 ≤ (∫ ω, star (F.toFun (siteReflect ω)) * F.toFun ω ∂μ).re) ∧
    (∀ F : PosObs M, 0 ≤ (∫ ω, star (F.toFun (siteReflect ω)) * (shiftPosObs M F).toFun ω ∂μ).re) := by
  rcases hlim with ⟨k, hk_pos, hk_mono, htendsto⟩
  -- Helper: L² approximation of any PosObs F supported on A by continuous G supported on A
  have happrox : ∀ (F : PosObs M) (A : Finset LatticeSite) (hFA : SupportedOn A F.toFun)
      {ε : ℝ}, 0 < ε →
      ∃ G : LocalObs M.G, Continuous G ∧ SupportedOn A G ∧
        ∫ ω, ‖F.toFun ω - G ω‖ ^ 2 ∂μ < ε ^ 2 := by
    intro F A hFA ε hε
    rcases F.bdd with ⟨CF, hCF, hFb⟩
    let projA : LatticeConfig M.G → ({x // x ∈ A} → M.G) := fun ω x => ω x.1
    have hproj_cont : Continuous projA := continuous_pi fun x => continuous_apply x.1
    let liftA : ({x // x ∈ A} → M.G) → LatticeConfig M.G :=
      fun η x => if hx : x ∈ A then η ⟨x, hx⟩ else 1
    have hlift_meas : Measurable liftA :=
      measurable_pi_iff.mpr fun x => by
        by_cases hx : x ∈ A
        · simpa [liftA, hx] using measurable_pi_apply (⟨x, hx⟩ : {y // y ∈ A})
        · simp [liftA, hx]
    let fA : ({x // x ∈ A} → M.G) → ℂ := fun η => F.toFun (liftA η)
    have hfA_meas : Measurable fA := F.meas.comp hlift_meas
    have hfA_eq : ∀ ω, F.toFun ω = fA (projA ω) := fun ω => hFA ω (liftA (projA ω))
      (fun x hx => by simp [liftA, projA, hx])
    let νA : Measure ({x // x ∈ A} → M.G) := Measure.map projA μ
    have : IsProbabilityMeasure νA :=
      ⟨by rw [Measure.map_apply hproj_cont.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    obtain ⟨gA, hgA⟩ := exists_continuous_L2_approx_on_pi M {x // x ∈ A} νA fA hfA_meas CF hCF
      (fun η => hFb (liftA η)) hε
    refine ⟨fun ω => gA (projA ω), gA.continuous.comp hproj_cont,
      fun ω₁ ω₂ h => congrArg gA (funext fun x => h x.1 x.2), ?_⟩
    have hmeas_sq : Measurable (fun η : {x // x ∈ A} → M.G => ‖fA η - gA η‖ ^ 2) :=
      (hfA_meas.sub gA.continuous.measurable).norm.pow_const 2
    have heq_int : ∫ ω, ‖F.toFun ω - gA (projA ω)‖ ^ 2 ∂μ = ∫ η, ‖fA η - gA η‖ ^ 2 ∂νA := by
      rw [integral_map hproj_cont.measurable.aemeasurable hmeas_sq.aestronglyMeasurable]
      congr 1; funext ω; rw [hfA_eq ω]
    rw [heq_int]
    exact hgA
  -- Helper: Cauchy-Schwarz continuity of ∫ star(F(θ ω)) * F(T ω) ∂μ in L²(μ)
  have hL2_pass : ∀ (T : LatticeConfig M.G → LatticeConfig M.G)
      (hT_meas : Measurable T) (hT_inv : Measure.map T μ = μ)
      (F : PosObs M)
      (hcont_pos : ∀ (A : Finset LatticeSite) (G : LocalObs M.G),
        (∀ x ∈ A, 0 ≤ x.1) → Continuous G → SupportedOn A G →
        0 ≤ (∫ ω, star (G (siteReflect ω)) * G (T ω) ∂μ).re),
      0 ≤ (∫ ω, star (F.toFun (siteReflect ω)) * F.toFun (T ω) ∂μ).re := by
    intro T hT_meas hT_inv F hcont_pos
    rcases F.supp with ⟨A, hA_nn, hFA⟩
    rcases F.bdd with ⟨CF, hCF, hFb⟩
    by_contra hneg
    push Not at hneg
    set δ : ℝ := -(∫ ω, star (F.toFun (siteReflect ω)) * F.toFun (T ω) ∂μ).re
    have hδ_pos : 0 < δ := by linarith
    set ε : ℝ := min 1 (δ / (2 * (CF + 1) + 1))
    have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hδ_pos (by positivity))
    obtain ⟨G, hG_cont, hGA, hL2⟩ := happrox F A hFA hε_pos
    have hG_pos := hcont_pos A G hA_nn hG_cont hGA
    -- Bound ‖∫ star(F(θ)) F(T) - ∫ star(G(θ)) G(T)‖ ≤ ε * (2 CF + ε) < δ
    have hnorm_G : ∃ CG, ∀ ω, ‖G ω‖ ≤ CG :=
      ⟨‖(⟨G, hG_cont⟩ : C(LatticeConfig M.G, ℂ))‖,
        fun ω => ContinuousMap.norm_coe_le_norm ⟨G, hG_cont⟩ ω⟩
    rcases hnorm_G with ⟨CG, hGb⟩
    have hCG_nn : 0 ≤ CG := le_trans (norm_nonneg (G (fun _ => 1))) (hGb _)
    have hintFF : Integrable (fun ω => star (F.toFun (siteReflect ω)) * F.toFun (T ω)) μ :=
      (integrable_const (CF * CF)).mono'
        ((continuous_star.measurable.comp (F.meas.comp (measurable_siteReflect M))).mul
          (F.meas.comp hT_meas)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [norm_mul, norm_star]; exact mul_le_mul (hFb _) (hFb _) (norm_nonneg _) hCF)
    have hintGG : Integrable (fun ω => star (G (siteReflect ω)) * G (T ω)) μ :=
      (integrable_const (CG * CG)).mono'
        ((continuous_star.measurable.comp (hG_cont.measurable.comp (measurable_siteReflect M))).mul
          (hG_cont.measurable.comp hT_meas)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [norm_mul, norm_star]; exact mul_le_mul (hGb _) (hGb _) (norm_nonneg _) hCG_nn)
    have hdiff_le : ‖(∫ ω, star (F.toFun (siteReflect ω)) * F.toFun (T ω) ∂μ) -
        (∫ ω, star (G (siteReflect ω)) * G (T ω) ∂μ)‖ ≤
        ∫ ω, (‖F.toFun (siteReflect ω) - G (siteReflect ω)‖ * ‖F.toFun (T ω)‖ +
              ‖G (siteReflect ω)‖ * ‖F.toFun (T ω) - G (T ω)‖) ∂μ := by
      rw [← integral_sub hintFF hintGG]
      refine le_trans (norm_integral_le_integral_norm _) ?_
      have hint_rhs : Integrable (fun ω =>
          ‖F.toFun (siteReflect ω) - G (siteReflect ω)‖ * ‖F.toFun (T ω)‖ +
          ‖G (siteReflect ω)‖ * ‖F.toFun (T ω) - G (T ω)‖) μ :=
        (integrable_const ((CF + CG) * CF + CG * (CF + CG))).mono'
          (((((F.meas.comp (measurable_siteReflect M)).sub (hG_cont.measurable.comp (measurable_siteReflect M))).norm.mul
            (F.meas.comp hT_meas).norm).add
            ((hG_cont.measurable.comp (measurable_siteReflect M)).norm.mul
              ((F.meas.comp hT_meas).sub (hG_cont.measurable.comp hT_meas)).norm))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
            refine add_le_add
              (mul_le_mul (le_trans (norm_sub_le _ _) (add_le_add (hFb _) (hGb _))) (hFb _) (norm_nonneg _) (by linarith))
              (mul_le_mul (hGb _) (le_trans (norm_sub_le _ _) (add_le_add (hFb _) (hGb _))) (norm_nonneg _) hCG_nn))
      refine integral_mono (hintFF.sub hintGG).norm hint_rhs fun ω => ?_
      have hsplit : star (F.toFun (siteReflect ω)) * F.toFun (T ω) -
          star (G (siteReflect ω)) * G (T ω) =
          star (F.toFun (siteReflect ω) - G (siteReflect ω)) * F.toFun (T ω) +
          star (G (siteReflect ω)) * (F.toFun (T ω) - G (T ω)) := by
        rw [star_sub]; ring
      rw [hsplit]
      calc ‖star (F.toFun (siteReflect ω) - G (siteReflect ω)) * F.toFun (T ω) +
            star (G (siteReflect ω)) * (F.toFun (T ω) - G (T ω))‖
          ≤ ‖star (F.toFun (siteReflect ω) - G (siteReflect ω)) * F.toFun (T ω)‖ +
            ‖star (G (siteReflect ω)) * (F.toFun (T ω) - G (T ω))‖ := norm_add_le _ _
        _ = ‖F.toFun (siteReflect ω) - G (siteReflect ω)‖ * ‖F.toFun (T ω)‖ +
            ‖G (siteReflect ω)‖ * ‖F.toFun (T ω) - G (T ω)‖ := by
              rw [norm_mul, norm_mul, norm_star, norm_star]
    -- Use 2ab ≤ a²/ε + ε b² on both terms to avoid sqrt!
    have hL2_refl : ∫ ω, ‖F.toFun (siteReflect ω) - G (siteReflect ω)‖ ^ 2 ∂μ =
        ∫ ω, ‖F.toFun ω - G ω‖ ^ 2 ∂μ := by
      have hm : AEStronglyMeasurable (fun ω => ‖F.toFun ω - G ω‖ ^ 2) μ :=
        ((F.meas.sub hG_cont.measurable).norm.pow_const 2).aestronglyMeasurable
      have h := integral_map (measurable_siteReflect M).aemeasurable (by rw [hrefl]; exact hm)
      rw [hrefl] at h
      exact h.symm
    have hL2_T : ∫ ω, ‖F.toFun (T ω) - G (T ω)‖ ^ 2 ∂μ = ∫ ω, ‖F.toFun ω - G ω‖ ^ 2 ∂μ := by
      have hm : AEStronglyMeasurable (fun ω => ‖F.toFun ω - G ω‖ ^ 2) μ :=
        ((F.meas.sub hG_cont.measurable).norm.pow_const 2).aestronglyMeasurable
      have h := integral_map hT_meas.aemeasurable (by rw [hT_inv]; exact hm)
      rw [hT_inv] at h
      exact h.symm
    have hG_L2 : ∫ ω, ‖G (siteReflect ω)‖ ^ 2 ∂μ ≤ (CF + ε) ^ 2 := by
      have h1 : ∫ ω, ‖G (siteReflect ω)‖ ^ 2 ∂μ = ∫ ω, ‖G ω‖ ^ 2 ∂μ := by
        have hm : AEStronglyMeasurable (fun ω => ‖G ω‖ ^ 2) μ :=
          (hG_cont.measurable.norm.pow_const 2).aestronglyMeasurable
        have h := integral_map (measurable_siteReflect M).aemeasurable (by rw [hrefl]; exact hm)
        rw [hrefl] at h; exact h.symm
      rw [h1]
      have hintD : Integrable (fun ω => ‖F.toFun ω - G ω‖ ^ 2) μ :=
        (integrable_const ((CF + CG) ^ 2)).mono'
          ((F.meas.sub hG_cont.measurable).norm.pow_const 2).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have htri : ‖F.toFun ω - G ω‖ ≤ CF + CG := le_trans (norm_sub_le _ _) (add_le_add (hFb _) (hGb _))
            nlinarith [norm_nonneg (F.toFun ω - G ω)])
      have hintG : Integrable (fun ω => ‖G ω‖ ^ 2) μ :=
        (hG_cont.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_rhs : Integrable (fun ω => CF ^ 2 + CF * (ε + ‖F.toFun ω - G ω‖ ^ 2 / ε) + ‖F.toFun ω - G ω‖ ^ 2) μ :=
        ((integrable_const (CF ^ 2)).add (((integrable_const ε).add (hintD.div_const ε)).const_mul CF)).add hintD
      have hle_int := integral_mono hintG hint_rhs (fun ω => by
        have htri : ‖G ω‖ ≤ CF + ‖F.toFun ω - G ω‖ := by
          have h1 := norm_sub_le (F.toFun ω) (F.toFun ω - G ω)
          simp only [sub_sub_cancel] at h1
          linarith [hFb ω]
        have hAM : 2 * ‖F.toFun ω - G ω‖ ≤ ε + ‖F.toFun ω - G ω‖ ^ 2 / ε := by
          have hsq : 0 ≤ (‖F.toFun ω - G ω‖ - ε) ^ 2 / ε := div_nonneg (sq_nonneg _) (le_of_lt hε_pos)
          have hrew : (‖F.toFun ω - G ω‖ - ε) ^ 2 / ε = ‖F.toFun ω - G ω‖ ^ 2 / ε - 2 * ‖F.toFun ω - G ω‖ + ε := by
            field_simp [ne_of_gt hε_pos]; ring
          linarith
        nlinarith [norm_nonneg (G ω), norm_nonneg (F.toFun ω - G ω)])
      have heval : ∫ ω, (CF ^ 2 + CF * (ε + ‖F.toFun ω - G ω‖ ^ 2 / ε) + ‖F.toFun ω - G ω‖ ^ 2) ∂μ =
          CF ^ 2 + CF * (ε + (∫ ω, ‖F.toFun ω - G ω‖ ^ 2 ∂μ) / ε) + ∫ ω, ‖F.toFun ω - G ω‖ ^ 2 ∂μ := by
        have hA := integral_add (f := fun ω => CF ^ 2 + CF * (ε + ‖F.toFun ω - G ω‖ ^ 2 / ε))
          (g := fun ω => ‖F.toFun ω - G ω‖ ^ 2)
          ((integrable_const (CF ^ 2)).add (((integrable_const ε).add (hintD.div_const ε)).const_mul CF)) hintD
        have hB := integral_add (f := fun _ : LatticeConfig M.G => CF ^ 2)
          (g := fun ω => CF * (ε + ‖F.toFun ω - G ω‖ ^ 2 / ε))
          (integrable_const (CF ^ 2)) (((integrable_const ε).add (hintD.div_const ε)).const_mul CF)
        have hC := integral_add (f := fun _ : LatticeConfig M.G => ε)
          (g := fun ω => ‖F.toFun ω - G ω‖ ^ 2 / ε)
          (integrable_const ε) (hintD.div_const ε)
        rw [hA, hB, integral_const_mul, hC, integral_div, integral_const, integral_const]
        simp
      rw [heval] at hle_int
      have hdiv_lt : (∫ ω, ‖F.toFun ω - G ω‖ ^ 2 ∂μ) / ε < ε := by
        rw [div_lt_iff₀ hε_pos]; nlinarith
      nlinarith
    -- Now bound both terms in hdiff_le using ab ≤ (a²/(2ε) + ε b²/2) for second term and a*CF ≤ CF*(ε/2 + a²/(2ε))
    have hint1 : Integrable (fun ω => ‖F.toFun (siteReflect ω) - G (siteReflect ω)‖ ^ 2) μ :=
      (integrable_const ((CF + CG) ^ 2)).mono'
        (((F.meas.comp (measurable_siteReflect M)).sub (hG_cont.measurable.comp (measurable_siteReflect M))).norm.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have htri := le_trans (norm_sub_le (F.toFun (siteReflect ω)) (G (siteReflect ω))) (add_le_add (hFb _) (hGb _))
          nlinarith [norm_nonneg (F.toFun (siteReflect ω) - G (siteReflect ω))])
    have hint2 : Integrable (fun ω => ‖F.toFun (T ω) - G (T ω)‖ ^ 2) μ :=
      (integrable_const ((CF + CG) ^ 2)).mono'
        (((F.meas.comp hT_meas).sub (hG_cont.measurable.comp hT_meas)).norm.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have htri := le_trans (norm_sub_le (F.toFun (T ω)) (G (T ω))) (add_le_add (hFb _) (hGb _))
          nlinarith [norm_nonneg (F.toFun (T ω) - G (T ω))])
    have hintG2 : Integrable (fun ω => ‖G (siteReflect ω)‖ ^ 2) μ :=
      ((hG_cont.comp (continuous_pi fun x => continuous_apply (-x.1, x.2))).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_lhs_sum : Integrable (fun ω =>
        ‖F.toFun (siteReflect ω) - G (siteReflect ω)‖ * ‖F.toFun (T ω)‖ +
        ‖G (siteReflect ω)‖ * ‖F.toFun (T ω) - G (T ω)‖) μ :=
      (integrable_const ((CF + CG) * CF + CG * (CF + CG))).mono'
        (((((F.meas.comp (measurable_siteReflect M)).sub (hG_cont.measurable.comp (measurable_siteReflect M))).norm.mul
          (F.meas.comp hT_meas).norm).add
          ((hG_cont.measurable.comp (measurable_siteReflect M)).norm.mul
            ((F.meas.comp hT_meas).sub (hG_cont.measurable.comp hT_meas)).norm))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
          refine add_le_add
            (mul_le_mul (le_trans (norm_sub_le _ _) (add_le_add (hFb _) (hGb _))) (hFb _) (norm_nonneg _) (by linarith))
            (mul_le_mul (hGb _) (le_trans (norm_sub_le _ _) (add_le_add (hFb _) (hGb _))) (norm_nonneg _) hCG_nn))
    -- Pick t = (CF + ε) > 0: ab ≤ (a² / (2t) + t b² / 2)
    set t : ℝ := CF + ε
    have ht_pos : 0 < t := by linarith
    have hint_ub : Integrable (fun ω =>
        (CF * (ε / 2) + (CF / (2 * ε)) * ‖F.toFun (siteReflect ω) - G (siteReflect ω)‖ ^ 2) +
        ((ε / (2 * t)) * ‖G (siteReflect ω)‖ ^ 2 + (t / (2 * ε)) * ‖F.toFun (T ω) - G (T ω)‖ ^ 2)) μ :=
      ((integrable_const _).add (hint1.const_mul _)).add ((hintG2.const_mul _).add (hint2.const_mul _))
    have hstep_ub := integral_mono hint_lhs_sum hint_ub fun ω => by
      refine add_le_add ?_ ?_
      · have hsq : 0 ≤ (‖F.toFun (siteReflect ω) - G (siteReflect ω)‖ - ε) ^ 2 / (2 * ε) :=
          div_nonneg (sq_nonneg _) (by positivity)
        have hrew : (‖F.toFun (siteReflect ω) - G (siteReflect ω)‖ - ε) ^ 2 / (2 * ε) =
            ‖F.toFun (siteReflect ω) - G (siteReflect ω)‖ ^ 2 / (2 * ε) -
              ‖F.toFun (siteReflect ω) - G (siteReflect ω)‖ + ε / 2 := by
          field_simp [ne_of_gt hε_pos]; ring
        have h1 : ‖F.toFun (siteReflect ω) - G (siteReflect ω)‖ ≤
            ε / 2 + ‖F.toFun (siteReflect ω) - G (siteReflect ω)‖ ^ 2 / (2 * ε) := by linarith
        have h2 : ‖F.toFun (siteReflect ω) - G (siteReflect ω)‖ * ‖F.toFun (T ω)‖ ≤
            (ε / 2 + ‖F.toFun (siteReflect ω) - G (siteReflect ω)‖ ^ 2 / (2 * ε)) * CF :=
          mul_le_mul h1 (hFb _) (norm_nonneg _) (by positivity)
        calc ‖F.toFun (siteReflect ω) - G (siteReflect ω)‖ * ‖F.toFun (T ω)‖
            ≤ (ε / 2 + ‖F.toFun (siteReflect ω) - G (siteReflect ω)‖ ^ 2 / (2 * ε)) * CF := h2
          _ = CF * (ε / 2) + (CF / (2 * ε)) * ‖F.toFun (siteReflect ω) - G (siteReflect ω)‖ ^ 2 := by ring
      · have hsq : 0 ≤ (ε * ‖G (siteReflect ω)‖ - t * ‖F.toFun (T ω) - G (T ω)‖) ^ 2 / (2 * ε * t) :=
          div_nonneg (sq_nonneg _) (by positivity)
        have hrew : (ε * ‖G (siteReflect ω)‖ - t * ‖F.toFun (T ω) - G (T ω)‖) ^ 2 / (2 * ε * t) =
            (ε / (2 * t)) * ‖G (siteReflect ω)‖ ^ 2 +
              (t / (2 * ε)) * ‖F.toFun (T ω) - G (T ω)‖ ^ 2 -
              ‖G (siteReflect ω)‖ * ‖F.toFun (T ω) - G (T ω)‖ := by
          field_simp [ne_of_gt hε_pos, ne_of_gt ht_pos]; ring
        linarith
    have heval_ub :
        ∫ ω, ((CF * (ε / 2) + (CF / (2 * ε)) * ‖F.toFun (siteReflect ω) - G (siteReflect ω)‖ ^ 2) +
              ((ε / (2 * t)) * ‖G (siteReflect ω)‖ ^ 2 + (t / (2 * ε)) * ‖F.toFun (T ω) - G (T ω)‖ ^ 2)) ∂μ =
        CF * (ε / 2) + (CF / (2 * ε)) * (∫ ω, ‖F.toFun ω - G ω‖ ^ 2 ∂μ) +
        (ε / (2 * t)) * (∫ ω, ‖G (siteReflect ω)‖ ^ 2 ∂μ) +
        (t / (2 * ε)) * (∫ ω, ‖F.toFun ω - G ω‖ ^ 2 ∂μ) := by
      have hA := integral_add
        (f := fun ω => CF * (ε / 2) + (CF / (2 * ε)) * ‖F.toFun (siteReflect ω) - G (siteReflect ω)‖ ^ 2)
        (g := fun ω => (ε / (2 * t)) * ‖G (siteReflect ω)‖ ^ 2 + (t / (2 * ε)) * ‖F.toFun (T ω) - G (T ω)‖ ^ 2)
        ((integrable_const (CF * (ε / 2))).add (hint1.const_mul (CF / (2 * ε))))
        ((hintG2.const_mul (ε / (2 * t))).add (hint2.const_mul (t / (2 * ε))))
      have hB := integral_add
        (f := fun _ : LatticeConfig M.G => CF * (ε / 2))
        (g := fun ω => (CF / (2 * ε)) * ‖F.toFun (siteReflect ω) - G (siteReflect ω)‖ ^ 2)
        (integrable_const (CF * (ε / 2))) (hint1.const_mul (CF / (2 * ε)))
      have hC := integral_add
        (f := fun ω => (ε / (2 * t)) * ‖G (siteReflect ω)‖ ^ 2)
        (g := fun ω => (t / (2 * ε)) * ‖F.toFun (T ω) - G (T ω)‖ ^ 2)
        (hintG2.const_mul (ε / (2 * t))) (hint2.const_mul (t / (2 * ε)))
      rw [hA, hB, hC, integral_const, integral_const_mul, integral_const_mul, integral_const_mul,
        hL2_refl, hL2_T]
      simp only [probReal_univ, one_smul]
      ring
    rw [heval_ub] at hstep_ub
    have hterm1_le : (CF / (2 * ε)) * (∫ ω, ‖F.toFun ω - G ω‖ ^ 2 ∂μ) ≤ CF * (ε / 2) := by
      have h1 : (CF / (2 * ε)) * (∫ ω, ‖F.toFun ω - G ω‖ ^ 2 ∂μ) ≤ (CF / (2 * ε)) * ε ^ 2 :=
        mul_le_mul_of_nonneg_left (le_of_lt hL2) (by positivity)
      have h2 : (CF / (2 * ε)) * ε ^ 2 = CF * (ε / 2) := by field_simp [ne_of_gt hε_pos]
      linarith
    have hterm2_le : (ε / (2 * t)) * (∫ ω, ‖G (siteReflect ω)‖ ^ 2 ∂μ) ≤ ε * t / 2 := by
      have h1 : (ε / (2 * t)) * (∫ ω, ‖G (siteReflect ω)‖ ^ 2 ∂μ) ≤ (ε / (2 * t)) * t ^ 2 :=
        mul_le_mul_of_nonneg_left hG_L2 (by positivity)
      have h2 : (ε / (2 * t)) * t ^ 2 = ε * t / 2 := by field_simp [ne_of_gt ht_pos]
      linarith
    have hterm3_le : (t / (2 * ε)) * (∫ ω, ‖F.toFun ω - G ω‖ ^ 2 ∂μ) ≤ ε * t / 2 := by
      have h1 : (t / (2 * ε)) * (∫ ω, ‖F.toFun ω - G ω‖ ^ 2 ∂μ) ≤ (t / (2 * ε)) * ε ^ 2 :=
        mul_le_mul_of_nonneg_left (le_of_lt hL2) (by positivity)
      have h2 : (t / (2 * ε)) * ε ^ 2 = ε * t / 2 := by field_simp [ne_of_gt hε_pos]
      linarith
    have hdiff_lt_δ : ‖(∫ ω, star (F.toFun (siteReflect ω)) * F.toFun (T ω) ∂μ) -
        (∫ ω, star (G (siteReflect ω)) * G (T ω) ∂μ)‖ < δ := by
      have hle1 : ‖(∫ ω, star (F.toFun (siteReflect ω)) * F.toFun (T ω) ∂μ) -
          (∫ ω, star (G (siteReflect ω)) * G (T ω) ∂μ)‖ ≤ ε * (CF + t) := by
        linarith
      have hε1 : ε ≤ 1 := min_le_left _ _
      have hε2 : ε ≤ δ / (2 * (CF + 1) + 1) := min_le_right _ _
      have hmul : ε * (2 * (CF + 1) + 1) ≤ δ := (le_div_iff₀ (by positivity)).mp hε2
      have hlt : ε * (CF + t) < ε * (2 * (CF + 1) + 1) := by
        dsimp only [t]; nlinarith
      linarith
    have hre_diff := Complex.abs_re_le_norm
      ((∫ ω, star (F.toFun (siteReflect ω)) * F.toFun (T ω) ∂μ) -
       (∫ ω, star (G (siteReflect ω)) * G (T ω) ∂μ))
    rw [Complex.sub_re, abs_le] at hre_diff
    linarith
  -- Now prove both siteRP and bondRP!
  constructor
  · intro F
    refine hL2_pass id measurable_id Measure.map_id F ?_
    intro A G hA_nn hG_cont hGA
    -- Pass torus_siteRP_continuous through the subsequential limit
    have hprod_cont : Continuous (fun ω : LatticeConfig M.G => star (G (siteReflect ω)) * G ω) :=
      (continuous_star.comp (hG_cont.comp (continuous_pi fun x => continuous_apply (-x.1, x.2)))).mul hG_cont
    have hT := tendsto_integral_continuous_of_subseqLimit M hβ hk_pos htendsto ⟨_, hprod_cont⟩
    have hT_re := Complex.continuous_re.continuousAt.tendsto.comp hT
    -- Pick J₀ so k j > max_{x ∈ A} x.1
    let Mmax : ℕ := A.sup (fun x => x.1.toNat) + 1
    have hev : ∀ᶠ j in Filter.atTop,
        0 ≤ ((have : NeZero (2 * k j) := ⟨by have := hk_pos j; omega⟩
              ∫ V : TorusConfig M (2 * k j),
                star (G (siteReflect (periodicExtendTorus M (2 * k j) V))) *
                  G (periodicExtendTorus M (2 * k j) V)
                ∂(torusGibbsMeasure M (2 * k j) β))).re := by
      rw [Filter.eventually_atTop]
      refine ⟨Mmax, fun j hj => ?_⟩
      have hkj : Mmax ≤ k j := le_trans hj (hk_mono.id_le j)
      exact torus_siteRP_continuous M hβ (k j) (hk_pos j) A G hG_cont hGA fun x hx => by
        have hx0 := hA_nn x hx
        have hle : x.1.toNat ≤ A.sup (fun y : LatticeSite => y.1.toNat) :=
          Finset.le_sup (f := fun y : LatticeSite => y.1.toNat) hx
        exact ⟨hx0, by omega⟩
    exact ge_of_tendsto hT_re hev
  · intro F
    refine hL2_pass (shiftLattice 1 0) (measurable_shiftLattice M 1 0) (htrans 1 0) F ?_
    intro A G hA_nn hG_cont hGA
    have hprod_cont : Continuous (fun ω : LatticeConfig M.G =>
        star (G (siteReflect ω)) * G (shiftLattice 1 0 ω)) :=
      (continuous_star.comp (hG_cont.comp (continuous_pi fun x => continuous_apply (-x.1, x.2)))).mul
        (hG_cont.comp (continuous_pi fun x => continuous_apply (x.1 + 1, x.2 + 0)))
    have hT := tendsto_integral_continuous_of_subseqLimit M hβ hk_pos htendsto ⟨_, hprod_cont⟩
    have hT_re := Complex.continuous_re.continuousAt.tendsto.comp hT
    let Mmax : ℕ := A.sup (fun x => x.1.toNat) + 2
    have hev : ∀ᶠ j in Filter.atTop,
        0 ≤ ((have : NeZero (2 * k j) := ⟨by have := hk_pos j; omega⟩
              ∫ V : TorusConfig M (2 * k j),
                star (G (siteReflect (periodicExtendTorus M (2 * k j) V))) *
                  G (shiftLattice 1 0 (periodicExtendTorus M (2 * k j) V))
                ∂(torusGibbsMeasure M (2 * k j) β))).re := by
      rw [Filter.eventually_atTop]
      refine ⟨Mmax, fun j hj => ?_⟩
      have hkj : Mmax ≤ k j := le_trans hj (hk_mono.id_le j)
      exact torus_bondRP_continuous M hβ (k j) (by omega) A G hG_cont hGA fun x hx => by
        have hx0 := hA_nn x hx
        have hle : x.1.toNat ≤ A.sup (fun y : LatticeSite => y.1.toNat) :=
          Finset.le_sup (f := fun y : LatticeSite => y.1.toNat) hx
        exact ⟨hx0, by omega⟩
    exact ge_of_tendsto hT_re hev

/-! ### DLR Gibbs property (`IsGibbsState`) & Final Theorem -/

private def dlrExtend (M : PCMGroupRep) (Λ : Finset LatticeSite)
    (ω : LatticeConfig M.G) (η : {x // x ∈ Λ} → M.G) : LatticeConfig M.G :=
  fun x => if hx : x ∈ Λ then η ⟨x, hx⟩ else ω x

private noncomputable def dlrBoltzmann (M : PCMGroupRep) (β : ℝ) (Λ : Finset LatticeSite)
    (ω : LatticeConfig M.G) (η : {x // x ∈ Λ} → M.G) : ℝ :=
  let cfg := dlrExtend M Λ ω η
  let S := Λ ∪ latticeBoundary Λ
  Real.exp (∑ x ∈ S,
    ((if (x.1 + 1, x.2) ∈ S then β * M.interaction (cfg x) (cfg (x.1 + 1, x.2)) else 0) +
     (if (x.1, x.2 + 1) ∈ S then β * M.interaction (cfg x) (cfg (x.1, x.2 + 1)) else 0)))

private lemma dlrSubgraph_unpinned_eq (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β)
    (Λ : Finset LatticeSite) (ω : LatticeConfig M.G) :
    (dlrSubgraph M hβ Λ ω).unpinned = Λ := by
  ext x
  simp only [FiniteSubgraphData.unpinned, dlrSubgraph, latticeBoundary, Finset.mem_sdiff,
    Finset.mem_union]
  tauto

private def dlrUnpinnedEquiv (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β)
    (Λ : Finset LatticeSite) (ω : LatticeConfig M.G) :
    {x // x ∈ Λ} ≃ {x // x ∈ (dlrSubgraph M hβ Λ ω).unpinned} :=
  Equiv.subtypeEquivRight fun x =>
    (Finset.ext_iff.mp (dlrSubgraph_unpinned_eq M hβ Λ ω) x).symm

private lemma dlrBoltzmann_nonneg (M : PCMGroupRep) (β : ℝ) (Λ : Finset LatticeSite)
    (ω : LatticeConfig M.G) (η : {x // x ∈ Λ} → M.G) :
    0 ≤ dlrBoltzmann M β Λ ω η :=
  Real.exp_nonneg _

private lemma dlrSubgraph_extendConfig_comp (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β)
    (Λ : Finset LatticeSite) (ω : LatticeConfig M.G)
    (η : {x // x ∈ (dlrSubgraph M hβ Λ ω).unpinned} → M.G) :
    (dlrSubgraph M hβ Λ ω).extendConfig η =
      dlrExtend M Λ ω (fun x => η (dlrUnpinnedEquiv M hβ Λ ω x)) := by
  funext x
  dsimp only [FiniteSubgraphData.extendConfig, dlrExtend]
  by_cases hx : x ∈ Λ
  · have hx' : x ∈ (dlrSubgraph M hβ Λ ω).unpinned := by rw [dlrSubgraph_unpinned_eq]; exact hx
    simp only [hx, hx', ↓reduceDIte]
    rfl
  · have hx' : x ∉ (dlrSubgraph M hβ Λ ω).unpinned := by rw [dlrSubgraph_unpinned_eq]; exact hx
    simp only [hx, hx', ↓reduceDIte]
    rfl

private lemma finVolBoltzmann_dlr_comp (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β)
    (Λ : Finset LatticeSite) (ω : LatticeConfig M.G)
    (η : {x // x ∈ (dlrSubgraph M hβ Λ ω).unpinned} → M.G) :
    finVolBoltzmann M (dlrSubgraph M hβ Λ ω) η =
      dlrBoltzmann M β Λ ω (fun x => η (dlrUnpinnedEquiv M hβ Λ ω x)) := by
  unfold finVolBoltzmann dlrBoltzmann
  rw [dlrSubgraph_extendConfig_comp]
  rfl

private lemma finVolZ_dlr_eq (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β)
    (Λ : Finset LatticeSite) (ω : LatticeConfig M.G) :
    finVolZ M (dlrSubgraph M hβ Λ ω) =
      ∫ η : {x // x ∈ Λ} → M.G, dlrBoltzmann M β Λ ω η ∂(M.productHaar {x // x ∈ Λ}) := by
  unfold finVolZ
  simp_rw [finVolBoltzmann_dlr_comp M hβ Λ ω]
  exact integral_productHaar_comp_equiv M (dlrUnpinnedEquiv M hβ Λ ω) (dlrBoltzmann M β Λ ω)

private lemma finVolExpect_dlr_eq (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β)
    (Λ : Finset LatticeSite) (ω : LatticeConfig M.G) (F : LocalObs M.G) :
    finVolExpect M (dlrSubgraph M hβ Λ ω) F =
      ((finVolZ M (dlrSubgraph M hβ Λ ω) : ℝ) : ℂ)⁻¹ *
        ∫ η : {x // x ∈ Λ} → M.G,
          ((dlrBoltzmann M β Λ ω η : ℝ) : ℂ) * F (dlrExtend M Λ ω η)
          ∂(M.productHaar {x // x ∈ Λ}) := by
  unfold finVolExpect
  congr 1
  simp_rw [finVolBoltzmann_dlr_comp M hβ Λ ω, dlrSubgraph_extendConfig_comp M hβ Λ ω]
  exact integral_productHaar_comp_equiv M (dlrUnpinnedEquiv M hβ Λ ω)
    (fun η => ((dlrBoltzmann M β Λ ω η : ℝ) : ℂ) * F (dlrExtend M Λ ω η))

private lemma continuous_dlrExtend (M : PCMGroupRep) (Λ : Finset LatticeSite) :
    Continuous (fun p : LatticeConfig M.G × ({x // x ∈ Λ} → M.G) => dlrExtend M Λ p.1 p.2) := by
  refine continuous_pi fun x => ?_
  by_cases hx : x ∈ Λ
  · have hfun : (fun p : LatticeConfig M.G × ({x // x ∈ Λ} → M.G) => dlrExtend M Λ p.1 p.2 x) =
        fun p => p.2 ⟨x, hx⟩ := by funext p; simp [dlrExtend, hx]
    rw [hfun]; exact (continuous_apply (⟨x, hx⟩ : {y // y ∈ Λ})).comp continuous_snd
  · have hfun : (fun p : LatticeConfig M.G × ({x // x ∈ Λ} → M.G) => dlrExtend M Λ p.1 p.2 x) =
        fun p => p.1 x := by funext p; simp [dlrExtend, hx]
    rw [hfun]; exact (continuous_apply x).comp continuous_fst

private lemma continuous_interaction_pair {X : Type*} [TopologicalSpace X] (M : PCMGroupRep)
    {f g : X → M.G} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => M.interaction (f x) (g x)) :=
  Continuous.comp (g := fun p : M.G × M.G => M.interaction p.1 p.2)
    (f := fun x => (f x, g x)) (continuous_interaction M) (hf.prodMk hg)

private lemma continuous_dlrExtend_eta (M : PCMGroupRep) (Λ : Finset LatticeSite)
    (ω : LatticeConfig M.G) :
    Continuous (fun η : {x // x ∈ Λ} → M.G => dlrExtend M Λ ω η) :=
  Continuous.comp (g := fun p : LatticeConfig M.G × ({x // x ∈ Λ} → M.G) => dlrExtend M Λ p.1 p.2)
    (f := fun η => (ω, η)) (continuous_dlrExtend M Λ) (continuous_const.prodMk continuous_id)

private lemma continuous_dlrExtend_omega (M : PCMGroupRep) (Λ : Finset LatticeSite)
    (η : {x // x ∈ Λ} → M.G) :
    Continuous (fun ω : LatticeConfig M.G => dlrExtend M Λ ω η) :=
  Continuous.comp (g := fun p : LatticeConfig M.G × ({x // x ∈ Λ} → M.G) => dlrExtend M Λ p.1 p.2)
    (f := fun ω => (ω, η)) (continuous_dlrExtend M Λ) (continuous_id.prodMk continuous_const)

private lemma continuous_dlrBoltzmann (M : PCMGroupRep) (β : ℝ) (Λ : Finset LatticeSite) :
    Continuous (fun p : LatticeConfig M.G × ({x // x ∈ Λ} → M.G) => dlrBoltzmann M β Λ p.1 p.2) := by
  have hext := continuous_dlrExtend M Λ
  have hcoord : ∀ x : LatticeSite,
      Continuous (fun p : LatticeConfig M.G × ({x // x ∈ Λ} → M.G) => dlrExtend M Λ p.1 p.2 x) :=
    fun x => (continuous_apply x).comp hext
  have hpair : ∀ x y : LatticeSite,
      Continuous (fun p : LatticeConfig M.G × ({x // x ∈ Λ} → M.G) =>
        M.interaction (dlrExtend M Λ p.1 p.2 x) (dlrExtend M Λ p.1 p.2 y)) :=
    fun x y => continuous_interaction_pair M (hcoord x) (hcoord y)
  have hterm : ∀ x ∈ Λ ∪ latticeBoundary Λ,
      Continuous (fun p : LatticeConfig M.G × ({x // x ∈ Λ} → M.G) =>
        (if (x.1 + 1, x.2) ∈ Λ ∪ latticeBoundary Λ then
            β * M.interaction (dlrExtend M Λ p.1 p.2 x) (dlrExtend M Λ p.1 p.2 (x.1 + 1, x.2)) else 0) +
        (if (x.1, x.2 + 1) ∈ Λ ∪ latticeBoundary Λ then
            β * M.interaction (dlrExtend M Λ p.1 p.2 x) (dlrExtend M Λ p.1 p.2 (x.1, x.2 + 1)) else 0)) := by
    intro x _
    have h1 : Continuous (fun p : LatticeConfig M.G × ({x // x ∈ Λ} → M.G) =>
        if (x.1 + 1, x.2) ∈ Λ ∪ latticeBoundary Λ then
            β * M.interaction (dlrExtend M Λ p.1 p.2 x) (dlrExtend M Λ p.1 p.2 (x.1 + 1, x.2)) else 0) := by
      by_cases h : (x.1 + 1, x.2) ∈ Λ ∪ latticeBoundary Λ
      · simp only [h, ↓reduceIte]; exact continuous_const.mul (hpair x (x.1 + 1, x.2))
      · simp only [h, ↓reduceIte]; exact continuous_const
    have h2 : Continuous (fun p : LatticeConfig M.G × ({x // x ∈ Λ} → M.G) =>
        if (x.1, x.2 + 1) ∈ Λ ∪ latticeBoundary Λ then
            β * M.interaction (dlrExtend M Λ p.1 p.2 x) (dlrExtend M Λ p.1 p.2 (x.1, x.2 + 1)) else 0) := by
      by_cases h : (x.1, x.2 + 1) ∈ Λ ∪ latticeBoundary Λ
      · simp only [h, ↓reduceIte]; exact continuous_const.mul (hpair x (x.1, x.2 + 1))
      · simp only [h, ↓reduceIte]; exact continuous_const
    exact h1.add h2
  exact Real.continuous_exp.comp (continuous_finsetSum (Λ ∪ latticeBoundary Λ) hterm)

private lemma continuous_dlrBoltzmann_eta (M : PCMGroupRep) (β : ℝ) (Λ : Finset LatticeSite)
    (ω : LatticeConfig M.G) :
    Continuous (fun η : {x // x ∈ Λ} → M.G => dlrBoltzmann M β Λ ω η) :=
  Continuous.comp (g := fun p : LatticeConfig M.G × ({x // x ∈ Λ} → M.G) => dlrBoltzmann M β Λ p.1 p.2)
    (f := fun η => (ω, η)) (continuous_dlrBoltzmann M β Λ) (continuous_const.prodMk continuous_id)

private lemma continuous_dlrBoltzmann_omega (M : PCMGroupRep) (β : ℝ) (Λ : Finset LatticeSite)
    (η : {x // x ∈ Λ} → M.G) :
    Continuous (fun ω : LatticeConfig M.G => dlrBoltzmann M β Λ ω η) :=
  Continuous.comp (g := fun p : LatticeConfig M.G × ({x // x ∈ Λ} → M.G) => dlrBoltzmann M β Λ p.1 p.2)
    (f := fun ω => (ω, η)) (continuous_dlrBoltzmann M β Λ) (continuous_id.prodMk continuous_const)

private lemma dlrBoltzmann_bounds (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β)
    (Λ : Finset LatticeSite) (ω : LatticeConfig M.G) (η : {x // x ∈ Λ} → M.G) :
    Real.exp (-2 * β * (M.repDim : ℝ) * ((Λ ∪ latticeBoundary Λ).card : ℝ)) ≤
      dlrBoltzmann M β Λ ω η ∧
    dlrBoltzmann M β Λ ω η ≤
      Real.exp (2 * β * (M.repDim : ℝ) * ((Λ ∪ latticeBoundary Λ).card : ℝ)) := by
  set cfg := dlrExtend M Λ ω η
  set S := Λ ∪ latticeBoundary Λ
  have hterm : ∀ x ∈ S,
      -(2 * β * (M.repDim : ℝ)) ≤
        (if (x.1 + 1, x.2) ∈ S then β * M.interaction (cfg x) (cfg (x.1 + 1, x.2)) else 0) +
        (if (x.1, x.2 + 1) ∈ S then β * M.interaction (cfg x) (cfg (x.1, x.2 + 1)) else 0) ∧
      (if (x.1 + 1, x.2) ∈ S then β * M.interaction (cfg x) (cfg (x.1 + 1, x.2)) else 0) +
        (if (x.1, x.2 + 1) ∈ S then β * M.interaction (cfg x) (cfg (x.1, x.2 + 1)) else 0) ≤
        2 * β * (M.repDim : ℝ) := by
    intro x _
    have hb1 : |if (x.1 + 1, x.2) ∈ S then β * M.interaction (cfg x) (cfg (x.1 + 1, x.2)) else 0| ≤
        β * (M.repDim : ℝ) := by
      split_ifs
      · rw [abs_mul, abs_of_nonneg hβ]
        exact mul_le_mul_of_nonneg_left (interaction_abs_le M _ _) hβ
      · simp; positivity
    have hb2 : |if (x.1, x.2 + 1) ∈ S then β * M.interaction (cfg x) (cfg (x.1, x.2 + 1)) else 0| ≤
        β * (M.repDim : ℝ) := by
      split_ifs
      · rw [abs_mul, abs_of_nonneg hβ]
        exact mul_le_mul_of_nonneg_left (interaction_abs_le M _ _) hβ
      · simp; positivity
    rw [abs_le] at hb1 hb2
    constructor <;> linarith
  have hlo : -2 * β * (M.repDim : ℝ) * (S.card : ℝ) ≤
      ∑ x ∈ S, ((if (x.1 + 1, x.2) ∈ S then β * M.interaction (cfg x) (cfg (x.1 + 1, x.2)) else 0) +
                (if (x.1, x.2 + 1) ∈ S then β * M.interaction (cfg x) (cfg (x.1, x.2 + 1)) else 0)) := by
    calc -2 * β * (M.repDim : ℝ) * (S.card : ℝ)
        = ∑ _x ∈ S, (-(2 * β * (M.repDim : ℝ))) := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun x hx => (hterm x hx).1
  have hhi : ∑ x ∈ S, ((if (x.1 + 1, x.2) ∈ S then β * M.interaction (cfg x) (cfg (x.1 + 1, x.2)) else 0) +
                (if (x.1, x.2 + 1) ∈ S then β * M.interaction (cfg x) (cfg (x.1, x.2 + 1)) else 0)) ≤
      2 * β * (M.repDim : ℝ) * (S.card : ℝ) := by
    calc _ ≤ ∑ _x ∈ S, (2 * β * (M.repDim : ℝ)) := Finset.sum_le_sum fun x hx => (hterm x hx).2
      _ = 2 * β * (M.repDim : ℝ) * (S.card : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  exact ⟨Real.exp_le_exp.mpr hlo, Real.exp_le_exp.mpr hhi⟩

private lemma finVolZ_pos_dlr (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β)
    (Λ : Finset LatticeSite) (ω : LatticeConfig M.G) :
    0 < finVolZ M (dlrSubgraph M hβ Λ ω) := by
  rw [finVolZ_dlr_eq M hβ Λ ω]
  set c : ℝ := Real.exp (-2 * β * (M.repDim : ℝ) * ((Λ ∪ latticeBoundary Λ).card : ℝ))
  set B : ℝ := Real.exp (2 * β * (M.repDim : ℝ) * ((Λ ∪ latticeBoundary Λ).card : ℝ))
  have hc_pos : 0 < c := Real.exp_pos _
  have hcont : Continuous (dlrBoltzmann M β Λ ω) := continuous_dlrBoltzmann_eta M β Λ ω
  have hint : Integrable (dlrBoltzmann M β Λ ω) (M.productHaar {x // x ∈ Λ}) :=
    Integrable.of_bound hcont.aestronglyMeasurable B (Filter.Eventually.of_forall fun η => by
      rw [Real.norm_eq_abs, abs_of_nonneg (dlrBoltzmann_nonneg M β Λ ω η)]
      exact (dlrBoltzmann_bounds M hβ Λ ω η).2)
  have hle : ∫ _η : {x // x ∈ Λ} → M.G, c ∂(M.productHaar {x // x ∈ Λ}) ≤
      ∫ η : {x // x ∈ Λ} → M.G, dlrBoltzmann M β Λ ω η ∂(M.productHaar {x // x ∈ Λ}) :=
    integral_mono (integrable_const c) hint fun η => (dlrBoltzmann_bounds M hβ Λ ω η).1
  simp only [integral_const, probReal_univ, one_smul] at hle
  linarith

private lemma norm_finVolExpect_dlr_le (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β)
    (Λ : Finset LatticeSite) (ω : LatticeConfig M.G)
    (F : LocalObs M.G) (normF : ℝ) (_hnormF : 0 ≤ normF)
    (hF_meas : Measurable F) (hF_bdd : BoundedObs normF F) :
    ‖finVolExpect M (dlrSubgraph M hβ Λ ω) F‖ ≤ normF := by
  rw [finVolExpect_dlr_eq M hβ Λ ω F]
  have hZ : 0 < finVolZ M (dlrSubgraph M hβ Λ ω) := finVolZ_pos_dlr M hβ Λ ω
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ]
  set B : ℝ := Real.exp (2 * β * (M.repDim : ℝ) * ((Λ ∪ latticeBoundary Λ).card : ℝ))
  have hW_cont : Continuous (dlrBoltzmann M β Λ ω) := continuous_dlrBoltzmann_eta M β Λ ω
  have hext_cont : Continuous (dlrExtend M Λ ω) := continuous_dlrExtend_eta M Λ ω
  have hW_int : Integrable (dlrBoltzmann M β Λ ω) (M.productHaar {x // x ∈ Λ}) :=
    Integrable.of_bound hW_cont.aestronglyMeasurable B (Filter.Eventually.of_forall fun η => by
      rw [Real.norm_eq_abs, abs_of_nonneg (dlrBoltzmann_nonneg M β Λ ω η)]
      exact (dlrBoltzmann_bounds M hβ Λ ω η).2)
  have hWF_int : Integrable (fun η : {x // x ∈ Λ} → M.G =>
      ((dlrBoltzmann M β Λ ω η : ℝ) : ℂ) * F (dlrExtend M Λ ω η))
      (M.productHaar {x // x ∈ Λ}) :=
    Integrable.of_bound
      ((Complex.continuous_ofReal.measurable.comp hW_cont.measurable).mul
        (hF_meas.comp hext_cont.measurable)).aestronglyMeasurable (B * normF)
      (Filter.Eventually.of_forall fun η => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dlrBoltzmann_nonneg M β Λ ω η)]
        exact mul_le_mul (dlrBoltzmann_bounds M hβ Λ ω η).2 (hF_bdd _) (norm_nonneg _) (Real.exp_nonneg _))
  have hle : ‖∫ η : {x // x ∈ Λ} → M.G,
      ((dlrBoltzmann M β Λ ω η : ℝ) : ℂ) * F (dlrExtend M Λ ω η)
      ∂(M.productHaar {x // x ∈ Λ})‖ ≤
      finVolZ M (dlrSubgraph M hβ Λ ω) * normF := by
    calc ‖∫ η : {x // x ∈ Λ} → M.G,
            ((dlrBoltzmann M β Λ ω η : ℝ) : ℂ) * F (dlrExtend M Λ ω η)
            ∂(M.productHaar {x // x ∈ Λ})‖
        ≤ ∫ η : {x // x ∈ Λ} → M.G,
            ‖((dlrBoltzmann M β Λ ω η : ℝ) : ℂ) * F (dlrExtend M Λ ω η)‖
            ∂(M.productHaar {x // x ∈ Λ}) := norm_integral_le_integral_norm _
      _ ≤ ∫ η : {x // x ∈ Λ} → M.G, dlrBoltzmann M β Λ ω η * normF
            ∂(M.productHaar {x // x ∈ Λ}) :=
            integral_mono hWF_int.norm (hW_int.mul_const normF) fun η => by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dlrBoltzmann_nonneg M β Λ ω η)]
              exact mul_le_mul_of_nonneg_left (hF_bdd _) (dlrBoltzmann_nonneg M β Λ ω η)
      _ = finVolZ M (dlrSubgraph M hβ Λ ω) * normF := by
            rw [integral_mul_const, finVolZ_dlr_eq M hβ Λ ω]
  calc (finVolZ M (dlrSubgraph M hβ Λ ω))⁻¹ *
        ‖∫ η : {x // x ∈ Λ} → M.G,
          ((dlrBoltzmann M β Λ ω η : ℝ) : ℂ) * F (dlrExtend M Λ ω η)
          ∂(M.productHaar {x // x ∈ Λ})‖
      ≤ (finVolZ M (dlrSubgraph M hβ Λ ω))⁻¹ * (finVolZ M (dlrSubgraph M hβ Λ ω) * normF) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (le_of_lt hZ))
    _ = normF := by field_simp [ne_of_gt hZ]

private lemma continuous_finVolZ_dlr (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β)
    (Λ : Finset LatticeSite) :
    Continuous (fun ω : LatticeConfig M.G => finVolZ M (dlrSubgraph M hβ Λ ω)) := by
  have : TopologicalSpace.MetrizableSpace (LatticeConfig M.G) := pi_metrizableSpace M LatticeSite
  have hfun : (fun ω : LatticeConfig M.G => finVolZ M (dlrSubgraph M hβ Λ ω)) =
      fun ω => ∫ η : {x // x ∈ Λ} → M.G, dlrBoltzmann M β Λ ω η ∂(M.productHaar {x // x ∈ Λ}) :=
    funext fun ω => finVolZ_dlr_eq M hβ Λ ω
  rw [hfun]
  have hW_cont := continuous_dlrBoltzmann M β Λ
  set B : ℝ := Real.exp (2 * β * (M.repDim : ℝ) * ((Λ ∪ latticeBoundary Λ).card : ℝ))
  refine continuous_of_dominated (bound := fun _ : {x // x ∈ Λ} → M.G => B) ?_ ?_ (integrable_const B) ?_
  · intro ω; exact (continuous_dlrBoltzmann_eta M β Λ ω).aestronglyMeasurable
  · intro ω
    refine Filter.Eventually.of_forall fun η => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (dlrBoltzmann_nonneg M β Λ ω η)]
    exact (dlrBoltzmann_bounds M hβ Λ ω η).2
  · refine Filter.Eventually.of_forall fun η => ?_
    exact continuous_dlrBoltzmann_omega M β Λ η

private lemma continuous_finVolExpect_dlr (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β)
    (Λ : Finset LatticeSite) (F : LocalObs M.G) (hF_cont : Continuous F) :
    Continuous (fun ω : LatticeConfig M.G => finVolExpect M (dlrSubgraph M hβ Λ ω) F) := by
  have : TopologicalSpace.MetrizableSpace (LatticeConfig M.G) := pi_metrizableSpace M LatticeSite
  have hfun : (fun ω : LatticeConfig M.G => finVolExpect M (dlrSubgraph M hβ Λ ω) F) =
      fun ω => ((finVolZ M (dlrSubgraph M hβ Λ ω) : ℝ) : ℂ)⁻¹ *
        ∫ η : {x // x ∈ Λ} → M.G,
          ((dlrBoltzmann M β Λ ω η : ℝ) : ℂ) * F (dlrExtend M Λ ω η)
          ∂(M.productHaar {x // x ∈ Λ}) :=
    funext fun ω => finVolExpect_dlr_eq M hβ Λ ω F
  rw [hfun]
  have hW_cont := continuous_dlrBoltzmann M β Λ
  have hext_cont := continuous_dlrExtend M Λ
  have hZ_cont := continuous_finVolZ_dlr M hβ Λ
  set B : ℝ := Real.exp (2 * β * (M.repDim : ℝ) * ((Λ ∪ latticeBoundary Λ).card : ℝ))
  let fC : C(LatticeConfig M.G, ℂ) := ⟨F, hF_cont⟩
  have hNum_cont : Continuous (fun ω : LatticeConfig M.G =>
      ∫ η : {x // x ∈ Λ} → M.G,
        ((dlrBoltzmann M β Λ ω η : ℝ) : ℂ) * F (dlrExtend M Λ ω η)
        ∂(M.productHaar {x // x ∈ Λ})) := by
    refine continuous_of_dominated
      (bound := fun _ => B * ‖fC‖) ?_ ?_ (integrable_const (B * ‖fC‖)) ?_
    · intro ω
      have hc : Continuous (fun η : {x // x ∈ Λ} → M.G =>
          ((dlrBoltzmann M β Λ ω η : ℝ) : ℂ) * F (dlrExtend M Λ ω η)) :=
        (Complex.continuous_ofReal.comp (continuous_dlrBoltzmann_eta M β Λ ω)).mul
          (hF_cont.comp (continuous_dlrExtend_eta M Λ ω))
      exact hc.aestronglyMeasurable
    · intro ω
      refine Filter.Eventually.of_forall fun η => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dlrBoltzmann_nonneg M β Λ ω η)]
      exact mul_le_mul (dlrBoltzmann_bounds M hβ Λ ω η).2
        (ContinuousMap.norm_coe_le_norm fC _) (norm_nonneg _) (Real.exp_nonneg _)
    · refine Filter.Eventually.of_forall fun η => ?_
      exact (Complex.continuous_ofReal.comp (continuous_dlrBoltzmann_omega M β Λ η)).mul
        (hF_cont.comp (continuous_dlrExtend_omega M Λ η))
  refine Continuous.mul ?_ hNum_cont
  exact (Complex.continuous_ofReal.comp hZ_cont).inv₀ fun ω =>
    Complex.ofReal_ne_zero.mpr (ne_of_gt (finVolZ_pos_dlr M hβ Λ ω))

private lemma measurable_finVolExpect_dlr (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β)
    (Λ : Finset LatticeSite) (F : LocalObs M.G) (hF_meas : Measurable F) :
    Measurable (fun ω : LatticeConfig M.G => finVolExpect M (dlrSubgraph M hβ Λ ω) F) := by
  have hfun : (fun ω : LatticeConfig M.G => finVolExpect M (dlrSubgraph M hβ Λ ω) F) =
      fun ω => ((finVolZ M (dlrSubgraph M hβ Λ ω) : ℝ) : ℂ)⁻¹ *
        ∫ η : {x // x ∈ Λ} → M.G,
          ((dlrBoltzmann M β Λ ω η : ℝ) : ℂ) * F (dlrExtend M Λ ω η)
          ∂(M.productHaar {x // x ∈ Λ}) :=
    funext fun ω => finVolExpect_dlr_eq M hβ Λ ω F
  rw [hfun]
  have hW_cont := continuous_dlrBoltzmann M β Λ
  have hext_cont := continuous_dlrExtend M Λ
  have hZ_cont := continuous_finVolZ_dlr M hβ Λ
  refine (Complex.continuous_ofReal.measurable.comp hZ_cont.measurable).inv.mul ?_
  have hjoint : Measurable (fun p : LatticeConfig M.G × ({x // x ∈ Λ} → M.G) =>
      ((dlrBoltzmann M β Λ p.1 p.2 : ℝ) : ℂ) * F (dlrExtend M Λ p.1 p.2)) :=
    (Complex.continuous_ofReal.measurable.comp hW_cont.measurable).mul
      (hF_meas.comp hext_cont.measurable)
  exact (hjoint.stronglyMeasurable.integral_prod_right' (ν := M.productHaar {x // x ∈ Λ})).measurable

/-- Exact DLR identity on the even torus `(ℤ / (2k)ℤ)²` for continuous local `F` (supported on `A`)
and continuous local `H` (supported on `B` disjoint from `Λ`). -/
private lemma torus_dlr_eq_continuous (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β)
    (Λ A B : Finset LatticeSite) (hDisj : Disjoint B Λ)
    (F H : LocalObs M.G)
    (hF_cont : Continuous F) (hFA : SupportedOn A F)
    (hH_cont : Continuous H) (hHB : SupportedOn B H)
    (k : ℕ) (hk : 2 ≤ k)
    (hS_range : ∀ x ∈ A ∪ B ∪ Λ ∪ latticeBoundary Λ,
      -(k : ℤ) < x.1 ∧ x.1 < (k : ℤ) ∧ -(k : ℤ) < x.2 ∧ x.2 < (k : ℤ)) :
    have : NeZero (2 * k) := ⟨by omega⟩
    ∫ V : TorusConfig M (2 * k),
      F (periodicExtendTorus M (2 * k) V) * H (periodicExtendTorus M (2 * k) V)
      ∂(torusGibbsMeasure M (2 * k) β) =
    ∫ V : TorusConfig M (2 * k),
      finVolExpect M (dlrSubgraph M hβ Λ (periodicExtendTorus M (2 * k) V)) F *
        H (periodicExtendTorus M (2 * k) V)
      ∂(torusGibbsMeasure M (2 * k) β) := by
  have : NeZero (2 * k) := ⟨by omega⟩
  set m := 2 * k
  set S : Finset LatticeSite := A ∪ B ∪ Λ ∪ latticeBoundary Λ
  let red : LatticeSite → TorusSite m := fun x => ((x.1 : ZMod m), (x.2 : ZMod m))
  have hred_inj : ∀ x ∈ S, ∀ y ∈ S, red x = red y → x = y := by
    intro x hx y hy hxy
    have h1 := congrArg Prod.fst hxy
    have h2 := congrArg Prod.snd hxy
    dsimp only [red] at h1 h2
    have hsub1 : ((x.1 - y.1 : ℤ) : ZMod m) = 0 := by push_cast; rw [h1, sub_self]
    have hsub2 : ((x.2 - y.2 : ℤ) : ZMod m) = 0 := by push_cast; rw [h2, sub_self]
    have hdvd1 : (m : ℤ) ∣ (x.1 - y.1) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub1
    have hdvd2 : (m : ℤ) ∣ (x.2 - y.2) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub2
    rcases hS_range x hx with ⟨hx1l, hx1u, hx2l, hx2u⟩
    rcases hS_range y hy with ⟨hy1l, hy1u, hy2l, hy2u⟩
    have hm_int : (m : ℤ) = 2 * (k : ℤ) := by omega
    have heq1 : x.1 = y.1 := by
      rcases hdvd1 with ⟨q, hq⟩
      have hq0 : q = 0 := by nlinarith
      rw [hq0, mul_zero] at hq
      omega
    have heq2 : x.2 = y.2 := by
      rcases hdvd2 with ⟨q, hq⟩
      have hq0 : q = 0 := by nlinarith
      rw [hq0, mul_zero] at hq
      omega
    exact Prod.ext heq1 heq2
  classical
  let ΛT : Finset (TorusSite m) := Λ.image red
  have hΛ_sub : Λ ⊆ S := fun x hx => Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  have hbdry_sub : latticeBoundary Λ ⊆ S := fun x hx => Finset.mem_union_right _ hx
  have hA_sub : A ⊆ S := fun x hx =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  have hB_sub : B ⊆ S := fun x hx =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
  have hred_mem_ΛT_iff : ∀ x ∈ S, red x ∈ ΛT ↔ x ∈ Λ := by
    intro x hx
    constructor
    · intro h
      rcases Finset.mem_image.mp h with ⟨y, hy, hyx⟩
      have heq := hred_inj y (hΛ_sub hy) x hx hyx
      rwa [← heq]
    · intro h; exact Finset.mem_image_of_mem red h
  -- Bijection eΛ : {x // x ∈ Λ} ≃ {u // u ∈ ΛT}
  let invRed : {u : TorusSite m // u ∈ ΛT} → {x // x ∈ Λ} := fun u =>
    let h := Finset.mem_image.mp u.2
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  let eΛ : {x // x ∈ Λ} ≃ {u : TorusSite m // u ∈ ΛT} :=
    { toFun := fun x => ⟨red x.1, Finset.mem_image_of_mem red x.2⟩
      invFun := invRed
      left_inv := fun x => by
        apply Subtype.ext
        have h := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem red x.2))
        exact hred_inj _ (hΛ_sub h.1) x.1 (hΛ_sub x.2) h.2
      right_inv := fun u => by
        apply Subtype.ext
        exact (Classical.choose_spec (Finset.mem_image.mp u.2)).2 }
  let eSplit : TorusSite m ≃ {u : TorusSite m // u ∈ ΛT} ⊕ {u : TorusSite m // u ∉ ΛT} :=
    { toFun := fun u => if hu : u ∈ ΛT then Sum.inl ⟨u, hu⟩ else Sum.inr ⟨u, hu⟩
      invFun := fun s => match s with | Sum.inl u => u.1 | Sum.inr u => u.1
      left_inv := fun u => by by_cases hu : u ∈ ΛT <;> simp [hu]
      right_inv := fun s => by rcases s with ⟨u, hu⟩ | ⟨u, hu⟩ <;> simp [hu] }
  let mergeD : ({u : TorusSite m // u ∈ ΛT} → M.G) →
      ({u : TorusSite m // u ∉ ΛT} → M.G) → TorusConfig M m :=
    fun Vin Vout u => Sum.elim Vin Vout (eSplit u)
  have hmergeD_cont : Continuous (fun p : ({u : TorusSite m // u ∈ ΛT} → M.G) ×
      ({u : TorusSite m // u ∉ ΛT} → M.G) => mergeD p.1 p.2) := by
    refine continuous_pi fun u => ?_
    dsimp only [mergeD]
    cases eSplit u with
    | inl u1 => exact (continuous_apply u1).comp continuous_fst
    | inr u2 => exact (continuous_apply u2).comp continuous_snd
  have hmergeD_in : ∀ Vin Vout (u : TorusSite m) (hu : u ∈ ΛT), mergeD Vin Vout u = Vin ⟨u, hu⟩ := by
    intro Vin Vout u hu; simp [mergeD, eSplit, hu]
  have hmergeD_out : ∀ Vin Vout (u : TorusSite m) (hu : u ∉ ΛT), mergeD Vin Vout u = Vout ⟨u, hu⟩ := by
    intro Vin Vout u hu; simp [mergeD, eSplit, hu]
  let baseCfg : ({u : TorusSite m // u ∉ ΛT} → M.G) → LatticeConfig M.G :=
    fun Vout => periodicExtendTorus M m (mergeD (fun _ => 1) Vout)
  have hagree_S : ∀ Vin Vout (x : LatticeSite), x ∈ S →
      periodicExtendTorus M m (mergeD Vin Vout) x =
        dlrExtend M Λ (baseCfg Vout) (fun y => Vin (eΛ y)) x := by
    intro Vin Vout x hx
    dsimp only [dlrExtend]
    by_cases hxΛ : x ∈ Λ
    · have hred_in : red x ∈ ΛT := Finset.mem_image_of_mem red hxΛ
      simp only [hxΛ, ↓reduceDIte]
      change mergeD Vin Vout (red x) = Vin ⟨red x, hred_in⟩
      exact hmergeD_in Vin Vout (red x) hred_in
    · have hred_out : red x ∉ ΛT := fun h => hxΛ ((hred_mem_ΛT_iff x hx).mp h)
      simp only [hxΛ, ↓reduceDIte, baseCfg]
      change mergeD Vin Vout (red x) = mergeD (fun _ => 1) Vout (red x)
      rw [hmergeD_out Vin Vout _ hred_out, hmergeD_out (fun _ => 1) Vout _ hred_out]
  have hH_indep : ∀ Vin Vout,
      H (periodicExtendTorus M m (mergeD Vin Vout)) = H (baseCfg Vout) := by
    intro Vin Vout
    apply hHB
    intro x hxB
    have hxS := hB_sub hxB
    have hx_notΛ : x ∉ Λ := Finset.disjoint_left.mp hDisj hxB
    have hred_out : red x ∉ ΛT := fun h => hx_notΛ ((hred_mem_ΛT_iff x hxS).mp h)
    change mergeD Vin Vout (red x) = mergeD (fun _ => 1) Vout (red x)
    rw [hmergeD_out Vin Vout _ hred_out, hmergeD_out (fun _ => 1) Vout _ hred_out]
  have hF_ext : ∀ Vin Vout,
      F (periodicExtendTorus M m (mergeD Vin Vout)) =
        F (dlrExtend M Λ (baseCfg Vout) (fun y => Vin (eΛ y))) := by
    intro Vin Vout
    exact hFA _ _ fun x hxA => hagree_S Vin Vout x (hA_sub hxA)
  have hE_indep : ∀ Vin Vout,
      finVolExpect M (dlrSubgraph M hβ Λ (periodicExtendTorus M m (mergeD Vin Vout))) F =
      finVolExpect M (dlrSubgraph M hβ Λ (baseCfg Vout)) F := by
    intro Vin Vout
    have hpin_eq : ∀ x ∈ S, x ∉ Λ →
        periodicExtendTorus M m (mergeD Vin Vout) x = baseCfg Vout x := by
      intro x hxS hx_notΛ
      have hred_out : red x ∉ ΛT := fun h => hx_notΛ ((hred_mem_ΛT_iff x hxS).mp h)
      change mergeD Vin Vout (red x) = mergeD (fun _ => 1) Vout (red x)
      rw [hmergeD_out Vin Vout _ hred_out, hmergeD_out (fun _ => 1) Vout _ hred_out]
    have hext_eq : ∀ (η : {x // x ∈ Λ} → M.G) (x : LatticeSite), x ∈ S →
        dlrExtend M Λ (periodicExtendTorus M m (mergeD Vin Vout)) η x =
        dlrExtend M Λ (baseCfg Vout) η x := by
      intro η x hxS
      dsimp only [dlrExtend]
      by_cases hxΛ : x ∈ Λ
      · simp [hxΛ]
      · simp only [hxΛ, ↓reduceDIte]; exact hpin_eq x hxS hxΛ
    have hW_eq : ∀ η : {x // x ∈ Λ} → M.G,
        dlrBoltzmann M β Λ (periodicExtendTorus M m (mergeD Vin Vout)) η =
        dlrBoltzmann M β Λ (baseCfg Vout) η := by
      intro η
      dsimp only [dlrBoltzmann]
      congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxS : x ∈ S := by
        rcases Finset.mem_union.mp hx with h1 | h2
        · exact hΛ_sub h1
        · exact hbdry_sub h2
      congr 1
      · by_cases hx1 : (x.1 + 1, x.2) ∈ Λ ∪ latticeBoundary Λ
        · have hx1S : (x.1 + 1, x.2) ∈ S := by
            rcases Finset.mem_union.mp hx1 with h1 | h2
            · exact hΛ_sub h1
            · exact hbdry_sub h2
          simp only [hx1, ↓reduceIte]
          rw [hext_eq η x hxS, hext_eq η (x.1 + 1, x.2) hx1S]
        · simp [hx1]
      · by_cases hx2 : (x.1, x.2 + 1) ∈ Λ ∪ latticeBoundary Λ
        · have hx2S : (x.1, x.2 + 1) ∈ S := by
            rcases Finset.mem_union.mp hx2 with h1 | h2
            · exact hΛ_sub h1
            · exact hbdry_sub h2
          simp only [hx2, ↓reduceIte]
          rw [hext_eq η x hxS, hext_eq η (x.1, x.2 + 1) hx2S]
        · simp [hx2]
    rw [finVolExpect_dlr_eq M hβ Λ _ F, finVolExpect_dlr_eq M hβ Λ _ F,
        finVolZ_dlr_eq M hβ Λ _, finVolZ_dlr_eq M hβ Λ _]
    have hZ_eq : (∫ η : {x // x ∈ Λ} → M.G,
        dlrBoltzmann M β Λ (periodicExtendTorus M m (mergeD Vin Vout)) η ∂(M.productHaar {x // x ∈ Λ})) =
        ∫ η : {x // x ∈ Λ} → M.G, dlrBoltzmann M β Λ (baseCfg Vout) η ∂(M.productHaar {x // x ∈ Λ}) := by
      congr 1; funext η; exact hW_eq η
    have hNum_eq : (∫ η : {x // x ∈ Λ} → M.G,
        ((dlrBoltzmann M β Λ (periodicExtendTorus M m (mergeD Vin Vout)) η : ℝ) : ℂ) *
          F (dlrExtend M Λ (periodicExtendTorus M m (mergeD Vin Vout)) η) ∂(M.productHaar {x // x ∈ Λ})) =
        ∫ η : {x // x ∈ Λ} → M.G,
        ((dlrBoltzmann M β Λ (baseCfg Vout) η : ℝ) : ℂ) *
          F (dlrExtend M Λ (baseCfg Vout) η) ∂(M.productHaar {x // x ∈ Λ}) := by
      congr 1; funext η
      rw [hW_eq η, hFA _ _ (fun x hxA => hext_eq η x (hA_sub hxA))]
    rw [hZ_eq, hNum_eq]
  -- Exact Boltzmann factorization: torusBoltzmannWeight(mergeD Vin Vout) = C_out Vout * dlrBoltzmann(baseCfg Vout, Vin ∘ eΛ)
  let touchX : TorusSite m → Prop := fun u => u ∈ ΛT ∨ u + stepX m ∈ ΛT
  let touchY : TorusSite m → Prop := fun u => u ∈ ΛT ∨ u + stepY m ∈ ΛT
  let dlrTouchX : LatticeSite → Prop := fun x => x ∈ Λ ∨ (x.1 + 1, x.2) ∈ Λ
  let dlrTouchY : LatticeSite → Prop := fun x => x ∈ Λ ∨ (x.1, x.2 + 1) ∈ Λ
  let C_out : ({u : TorusSite m // u ∉ ΛT} → M.G) → ℝ := fun Vout =>
    let V0 := mergeD (fun _ => 1) Vout
    let ωb := baseCfg Vout
    Real.exp (
      -2 * β * (M.repDim : ℝ) * (Fintype.card (TorusSite m) : ℝ) +
      (∑ u ∈ Finset.univ.filter (fun u => ¬ touchX u), β * M.interaction (V0 u) (V0 (u + stepX m))) +
      (∑ u ∈ Finset.univ.filter (fun u => ¬ touchY u), β * M.interaction (V0 u) (V0 (u + stepY m))) -
      (∑ x ∈ (Λ ∪ latticeBoundary Λ).filter (fun x => ¬ dlrTouchX x),
        if (x.1 + 1, x.2) ∈ Λ ∪ latticeBoundary Λ then β * M.interaction (ωb x) (ωb (x.1 + 1, x.2)) else 0) -
      (∑ x ∈ (Λ ∪ latticeBoundary Λ).filter (fun x => ¬ dlrTouchY x),
        if (x.1, x.2 + 1) ∈ Λ ∪ latticeBoundary Λ then β * M.interaction (ωb x) (ωb (x.1, x.2 + 1)) else 0))
  have hW_factor : ∀ Vin Vout,
      torusBoltzmannWeight M m β (mergeD Vin Vout) =
        C_out Vout * dlrBoltzmann M β Λ (baseCfg Vout) (fun y => Vin (eΛ y)) := by
    intro Vin Vout
    set V := mergeD Vin Vout
    set V0 := mergeD (fun _ => 1) Vout
    set ωb := baseCfg Vout
    set η : {x // x ∈ Λ} → M.G := fun y => Vin (eΛ y)
    have hmatchX :
        ∑ u ∈ Finset.univ.filter touchX, β * M.interaction (V u) (V (u + stepX m)) =
        ∑ x ∈ (Λ ∪ latticeBoundary Λ).filter dlrTouchX,
          if (x.1 + 1, x.2) ∈ Λ ∪ latticeBoundary Λ then
            β * M.interaction (dlrExtend M Λ ωb η x) (dlrExtend M Λ ωb η (x.1 + 1, x.2))
          else 0 := by
      symm
      refine Finset.sum_bij (fun x _ => red x) ?_ ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨_, htx⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, touchX]
        rcases htx with h1 | h2
        · left; exact Finset.mem_image_of_mem red h1
        · right
          have hstep : red x + stepX m = red (x.1 + 1, x.2) := by ext <;> simp [red, stepX]
          rw [hstep]; exact Finset.mem_image_of_mem red h2
      · intro x₁ hx₁ x₂ hx₂ h
        have hS1 : x₁ ∈ S := by
          rcases Finset.mem_union.mp (Finset.mem_filter.mp hx₁).1 with a | b
          · exact hΛ_sub a
          · exact hbdry_sub b
        have hS2 : x₂ ∈ S := by
          rcases Finset.mem_union.mp (Finset.mem_filter.mp hx₂).1 with a | b
          · exact hΛ_sub a
          · exact hbdry_sub b
        exact hred_inj x₁ hS1 x₂ hS2 h
      · intro u hu
        have htu : touchX u := (Finset.mem_filter.mp hu).2
        rcases htu with hu1 | hu2
        · rcases Finset.mem_image.mp hu1 with ⟨x, hxΛ, rfl⟩
          refine ⟨x, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_union, dlrTouchX]
          exact ⟨Or.inl hxΛ, Or.inl hxΛ⟩
        · rcases Finset.mem_image.mp hu2 with ⟨y, hyΛ, hyu⟩
          refine ⟨(y.1 - 1, y.2), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_union, dlrTouchX]
            have hmem : (y.1 - 1, y.2) ∈ Λ ∨ (y.1 - 1, y.2) ∈ latticeBoundary Λ := by
              by_cases h : (y.1 - 1, y.2) ∈ Λ
              · exact Or.inl h
              · right
                simp only [latticeBoundary, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert,
                  Finset.mem_singleton]
                exact ⟨⟨y, hyΛ, Or.inr (Or.inl rfl)⟩, h⟩
            exact ⟨hmem, Or.inr (by simpa using hyΛ)⟩
          · have hstep : red (y.1 - 1, y.2) + stepX m = red y := by
              ext <;> simp [red, stepX]
            have hsub : red (y.1 - 1, y.2) = red y - stepX m := eq_sub_of_add_eq hstep
            rw [hsub, hyu, add_sub_cancel_right]
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxU, htx⟩
        have hx1_mem : (x.1 + 1, x.2) ∈ Λ ∪ latticeBoundary Λ := by
          rcases htx with hxΛ | hx1Λ
          · by_cases h : (x.1 + 1, x.2) ∈ Λ
            · exact Finset.mem_union_left _ h
            · refine Finset.mem_union_right _ ?_
              simp only [latticeBoundary, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert,
                Finset.mem_singleton]
              exact ⟨⟨x, hxΛ, Or.inl rfl⟩, h⟩
          · exact Finset.mem_union_left _ hx1Λ
        simp only [hx1_mem, ↓reduceIte]
        have hxS : x ∈ S := by
          rcases Finset.mem_union.mp hxU with a | b
          · exact hΛ_sub a
          · exact hbdry_sub b
        have hx1S : (x.1 + 1, x.2) ∈ S := by
          rcases Finset.mem_union.mp hx1_mem with a | b
          · exact hΛ_sub a
          · exact hbdry_sub b
        have hstep : red x + stepX m = red (x.1 + 1, x.2) := by ext <;> simp [red, stepX]
        rw [hstep, ← hagree_S Vin Vout x hxS, ← hagree_S Vin Vout (x.1 + 1, x.2) hx1S]
        rfl
    have hmatchY :
        ∑ u ∈ Finset.univ.filter touchY, β * M.interaction (V u) (V (u + stepY m)) =
        ∑ x ∈ (Λ ∪ latticeBoundary Λ).filter dlrTouchY,
          if (x.1, x.2 + 1) ∈ Λ ∪ latticeBoundary Λ then
            β * M.interaction (dlrExtend M Λ ωb η x) (dlrExtend M Λ ωb η (x.1, x.2 + 1))
          else 0 := by
      symm
      refine Finset.sum_bij (fun x _ => red x) ?_ ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨_, hty⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, touchY]
        rcases hty with h1 | h2
        · left; exact Finset.mem_image_of_mem red h1
        · right
          have hstep : red x + stepY m = red (x.1, x.2 + 1) := by ext <;> simp [red, stepY]
          rw [hstep]; exact Finset.mem_image_of_mem red h2
      · intro x₁ hx₁ x₂ hx₂ h
        have hS1 : x₁ ∈ S := by
          rcases Finset.mem_union.mp (Finset.mem_filter.mp hx₁).1 with a | b
          · exact hΛ_sub a
          · exact hbdry_sub b
        have hS2 : x₂ ∈ S := by
          rcases Finset.mem_union.mp (Finset.mem_filter.mp hx₂).1 with a | b
          · exact hΛ_sub a
          · exact hbdry_sub b
        exact hred_inj x₁ hS1 x₂ hS2 h
      · intro u hu
        have htu : touchY u := (Finset.mem_filter.mp hu).2
        rcases htu with hu1 | hu2
        · rcases Finset.mem_image.mp hu1 with ⟨x, hxΛ, rfl⟩
          refine ⟨x, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_union, dlrTouchY]
          exact ⟨Or.inl hxΛ, Or.inl hxΛ⟩
        · rcases Finset.mem_image.mp hu2 with ⟨y, hyΛ, hyu⟩
          refine ⟨(y.1, y.2 - 1), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_union, dlrTouchY]
            have hmem : (y.1, y.2 - 1) ∈ Λ ∨ (y.1, y.2 - 1) ∈ latticeBoundary Λ := by
              by_cases h : (y.1, y.2 - 1) ∈ Λ
              · exact Or.inl h
              · right
                simp only [latticeBoundary, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert,
                  Finset.mem_singleton]
                exact ⟨⟨y, hyΛ, Or.inr (Or.inr (Or.inr rfl))⟩, h⟩
            exact ⟨hmem, Or.inr (by simpa using hyΛ)⟩
          · have hstep : red (y.1, y.2 - 1) + stepY m = red y := by
              ext <;> simp [red, stepY]
            have hsub : red (y.1, y.2 - 1) = red y - stepY m := eq_sub_of_add_eq hstep
            rw [hsub, hyu, add_sub_cancel_right]
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxU, hty⟩
        have hx1_mem : (x.1, x.2 + 1) ∈ Λ ∪ latticeBoundary Λ := by
          rcases hty with hxΛ | hx1Λ
          · by_cases h : (x.1, x.2 + 1) ∈ Λ
            · exact Finset.mem_union_left _ h
            · refine Finset.mem_union_right _ ?_
              simp only [latticeBoundary, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert,
                Finset.mem_singleton]
              exact ⟨⟨x, hxΛ, Or.inr (Or.inr (Or.inl rfl))⟩, h⟩
          · exact Finset.mem_union_left _ hx1Λ
        simp only [hx1_mem, ↓reduceIte]
        have hxS : x ∈ S := by
          rcases Finset.mem_union.mp hxU with a | b
          · exact hΛ_sub a
          · exact hbdry_sub b
        have hx1S : (x.1, x.2 + 1) ∈ S := by
          rcases Finset.mem_union.mp hx1_mem with a | b
          · exact hΛ_sub a
          · exact hbdry_sub b
        have hstep : red x + stepY m = red (x.1, x.2 + 1) := by ext <;> simp [red, stepY]
        rw [hstep, ← hagree_S Vin Vout x hxS, ← hagree_S Vin Vout (x.1, x.2 + 1) hx1S]
        rfl
    have hnt_TX : ∑ u ∈ Finset.univ.filter (fun u => ¬ touchX u), β * M.interaction (V u) (V (u + stepX m)) =
        ∑ u ∈ Finset.univ.filter (fun u => ¬ touchX u), β * M.interaction (V0 u) (V0 (u + stepX m)) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hnt := (Finset.mem_filter.mp hu).2
      simp only [touchX, not_or] at hnt
      change β * M.interaction (mergeD Vin Vout u) (mergeD Vin Vout (u + stepX m)) =
        β * M.interaction (mergeD (fun _ => 1) Vout u) (mergeD (fun _ => 1) Vout (u + stepX m))
      rw [hmergeD_out Vin Vout u hnt.1, hmergeD_out (fun _ => 1) Vout u hnt.1,
          hmergeD_out Vin Vout (u + stepX m) hnt.2, hmergeD_out (fun _ => 1) Vout (u + stepX m) hnt.2]
    have hnt_TY : ∑ u ∈ Finset.univ.filter (fun u => ¬ touchY u), β * M.interaction (V u) (V (u + stepY m)) =
        ∑ u ∈ Finset.univ.filter (fun u => ¬ touchY u), β * M.interaction (V0 u) (V0 (u + stepY m)) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hnt := (Finset.mem_filter.mp hu).2
      simp only [touchY, not_or] at hnt
      change β * M.interaction (mergeD Vin Vout u) (mergeD Vin Vout (u + stepY m)) =
        β * M.interaction (mergeD (fun _ => 1) Vout u) (mergeD (fun _ => 1) Vout (u + stepY m))
      rw [hmergeD_out Vin Vout u hnt.1, hmergeD_out (fun _ => 1) Vout u hnt.1,
          hmergeD_out Vin Vout (u + stepY m) hnt.2, hmergeD_out (fun _ => 1) Vout (u + stepY m) hnt.2]
    have hnt_DX :
        ∑ x ∈ (Λ ∪ latticeBoundary Λ).filter (fun x => ¬ dlrTouchX x),
          (if (x.1 + 1, x.2) ∈ Λ ∪ latticeBoundary Λ then
            β * M.interaction (dlrExtend M Λ ωb η x) (dlrExtend M Λ ωb η (x.1 + 1, x.2)) else 0) =
        ∑ x ∈ (Λ ∪ latticeBoundary Λ).filter (fun x => ¬ dlrTouchX x),
          (if (x.1 + 1, x.2) ∈ Λ ∪ latticeBoundary Λ then β * M.interaction (ωb x) (ωb (x.1 + 1, x.2)) else 0) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hnt := (Finset.mem_filter.mp hx).2
      simp only [dlrTouchX, not_or] at hnt
      simp only [dlrExtend, hnt.1, hnt.2, ↓reduceDIte]
    have hnt_DY :
        ∑ x ∈ (Λ ∪ latticeBoundary Λ).filter (fun x => ¬ dlrTouchY x),
          (if (x.1, x.2 + 1) ∈ Λ ∪ latticeBoundary Λ then
            β * M.interaction (dlrExtend M Λ ωb η x) (dlrExtend M Λ ωb η (x.1, x.2 + 1)) else 0) =
        ∑ x ∈ (Λ ∪ latticeBoundary Λ).filter (fun x => ¬ dlrTouchY x),
          (if (x.1, x.2 + 1) ∈ Λ ∪ latticeBoundary Λ then β * M.interaction (ωb x) (ωb (x.1, x.2 + 1)) else 0) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hnt := (Finset.mem_filter.mp hx).2
      simp only [dlrTouchY, not_or] at hnt
      simp only [dlrExtend, hnt.1, hnt.2, ↓reduceDIte]
    unfold torusBoltzmannWeight dlrBoltzmann
    dsimp only [C_out]
    rw [← Real.exp_add]
    congr 1
    have htorus_exp : -(β / 2) * torusSqChordEnergy M V =
        -2 * β * (M.repDim : ℝ) * (Fintype.card (TorusSite m) : ℝ) +
        (∑ u : TorusSite m, β * M.interaction (V u) (V (u + stepX m))) +
        (∑ u : TorusSite m, β * M.interaction (V u) (V (u + stepY m))) := by
      unfold torusSqChordEnergy torusEdgeChord
      simp_rw [chordDist_sq_eq_interaction]
      rw [Finset.mul_sum]
      have hcard : ∑ _u : TorusSite m, (-2 * β * (M.repDim : ℝ)) =
          -2 * β * (M.repDim : ℝ) * (Fintype.card (TorusSite m) : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      rw [← hcard, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [htorus_exp]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ touchX,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ touchY,
        Finset.sum_add_distrib,
        ← Finset.sum_filter_add_sum_filter_not (Λ ∪ latticeBoundary Λ) dlrTouchX,
        ← Finset.sum_filter_add_sum_filter_not (Λ ∪ latticeBoundary Λ) dlrTouchY,
        hnt_DX, hnt_DY, hmatchX, hmatchY, hnt_TX, hnt_TY]
    ring
  -- Integrate both sides via integral_torusGibbsMeasure + eSplit + Fubini!
  dsimp only
  rw [integral_torusGibbsMeasure M m hβ _, integral_torusGibbsMeasure M m hβ _]
  congr 1
  let eSwap : TorusSite m ≃ {u : TorusSite m // u ∉ ΛT} ⊕ {u : TorusSite m // u ∈ ΛT} :=
    eSplit.trans (Equiv.sumComm _ _)
  have hreidx_lhs := integral_productHaar_comp_equiv M eSwap (fun V : TorusConfig M m =>
    ((torusBoltzmannWeight M m β V : ℝ) : ℂ) *
      (F (periodicExtendTorus M m V) * H (periodicExtendTorus M m V)))
  have hreidx_rhs := integral_productHaar_comp_equiv M eSwap (fun V : TorusConfig M m =>
    ((torusBoltzmannWeight M m β V : ℝ) : ℂ) *
      (finVolExpect M (dlrSubgraph M hβ Λ (periodicExtendTorus M m V)) F *
        H (periodicExtendTorus M m V)))
  rw [← hreidx_lhs, ← hreidx_rhs]
  have hmerge_swap : ∀ (Vout : {u : TorusSite m // u ∉ ΛT} → M.G)
      (Vin : {u : TorusSite m // u ∈ ΛT} → M.G),
      (fun u => Sum.elim Vout Vin (eSwap u)) = mergeD Vin Vout := by
    intro Vout Vin; funext u
    dsimp only [eSwap, mergeD, Equiv.trans_apply]
    cases eSplit u <;> rfl
  let fC : C(LatticeConfig M.G, ℂ) := ⟨F, hF_cont⟩
  let hC : C(LatticeConfig M.G, ℂ) := ⟨H, hH_cont⟩
  have hcont_lhs : Continuous (fun p : ({u : TorusSite m // u ∉ ΛT} → M.G) ×
      ({u : TorusSite m // u ∈ ΛT} → M.G) =>
      ((torusBoltzmannWeight M m β (fun u => Sum.elim p.1 p.2 (eSwap u)) : ℝ) : ℂ) *
        (F (periodicExtendTorus M m (fun u => Sum.elim p.1 p.2 (eSwap u))) *
          H (periodicExtendTorus M m (fun u => Sum.elim p.1 p.2 (eSwap u))))) := by
    have hfun : (fun p : ({u : TorusSite m // u ∉ ΛT} → M.G) × ({u : TorusSite m // u ∈ ΛT} → M.G) =>
        ((torusBoltzmannWeight M m β (fun u => Sum.elim p.1 p.2 (eSwap u)) : ℝ) : ℂ) *
          (F (periodicExtendTorus M m (fun u => Sum.elim p.1 p.2 (eSwap u))) *
            H (periodicExtendTorus M m (fun u => Sum.elim p.1 p.2 (eSwap u))))) =
        fun p => ((torusBoltzmannWeight M m β (mergeD p.2 p.1) : ℝ) : ℂ) *
          (F (periodicExtendTorus M m (mergeD p.2 p.1)) * H (periodicExtendTorus M m (mergeD p.2 p.1))) :=
      funext fun p => by rw [hmerge_swap p.1 p.2]
    rw [hfun]
    have hm : Continuous (fun p : ({u : TorusSite m // u ∉ ΛT} → M.G) × ({u : TorusSite m // u ∈ ΛT} → M.G) =>
        mergeD p.2 p.1) := hmergeD_cont.comp (continuous_snd.prodMk continuous_fst)
    exact (Complex.continuous_ofReal.comp ((continuous_torusBoltzmannWeight M m β).comp hm)).mul
      ((hF_cont.comp ((continuous_periodicExtendTorus M m).comp hm)).mul
        (hH_cont.comp ((continuous_periodicExtendTorus M m).comp hm)))
  have hcont_rhs : Continuous (fun p : ({u : TorusSite m // u ∉ ΛT} → M.G) ×
      ({u : TorusSite m // u ∈ ΛT} → M.G) =>
      ((torusBoltzmannWeight M m β (fun u => Sum.elim p.1 p.2 (eSwap u)) : ℝ) : ℂ) *
        (finVolExpect M (dlrSubgraph M hβ Λ (periodicExtendTorus M m (fun u => Sum.elim p.1 p.2 (eSwap u)))) F *
          H (periodicExtendTorus M m (fun u => Sum.elim p.1 p.2 (eSwap u))))) := by
    have hfun : (fun p : ({u : TorusSite m // u ∉ ΛT} → M.G) × ({u : TorusSite m // u ∈ ΛT} → M.G) =>
        ((torusBoltzmannWeight M m β (fun u => Sum.elim p.1 p.2 (eSwap u)) : ℝ) : ℂ) *
          (finVolExpect M (dlrSubgraph M hβ Λ (periodicExtendTorus M m (fun u => Sum.elim p.1 p.2 (eSwap u)))) F *
            H (periodicExtendTorus M m (fun u => Sum.elim p.1 p.2 (eSwap u))))) =
        fun p => ((torusBoltzmannWeight M m β (mergeD p.2 p.1) : ℝ) : ℂ) *
          (finVolExpect M (dlrSubgraph M hβ Λ (periodicExtendTorus M m (mergeD p.2 p.1))) F *
            H (periodicExtendTorus M m (mergeD p.2 p.1))) :=
      funext fun p => by rw [hmerge_swap p.1 p.2]
    rw [hfun]
    have hm : Continuous (fun p : ({u : TorusSite m // u ∉ ΛT} → M.G) × ({u : TorusSite m // u ∈ ΛT} → M.G) =>
        mergeD p.2 p.1) := hmergeD_cont.comp (continuous_snd.prodMk continuous_fst)
    exact (Complex.continuous_ofReal.comp ((continuous_torusBoltzmannWeight M m β).comp hm)).mul
      (((continuous_finVolExpect_dlr M hβ Λ F hF_cont).comp ((continuous_periodicExtendTorus M m).comp hm)).mul
        (hH_cont.comp ((continuous_periodicExtendTorus M m).comp hm)))
  have hint_lhs : Integrable (fun p : ({u : TorusSite m // u ∉ ΛT} → M.G) ×
      ({u : TorusSite m // u ∈ ΛT} → M.G) =>
      ((torusBoltzmannWeight M m β (fun u => Sum.elim p.1 p.2 (eSwap u)) : ℝ) : ℂ) *
        (F (periodicExtendTorus M m (fun u => Sum.elim p.1 p.2 (eSwap u))) *
          H (periodicExtendTorus M m (fun u => Sum.elim p.1 p.2 (eSwap u)))))
      ((M.productHaar _).prod (M.productHaar _)) :=
    Integrable.of_bound hcont_lhs.aestronglyMeasurable (‖fC‖ * ‖hC‖) (Filter.Eventually.of_forall fun p => by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hW_nn : 0 ≤ torusBoltzmannWeight M m β (fun u => Sum.elim p.1 p.2 (eSwap u)) := Real.exp_nonneg _
      rw [abs_of_nonneg hW_nn]
      have hW1 := (torusBoltzmannWeight_bounds M m hβ (fun u => Sum.elim p.1 p.2 (eSwap u))).2
      set ωp : LatticeConfig M.G := periodicExtendTorus M m (fun u => Sum.elim p.1 p.2 (eSwap u))
      have hFH : ‖F ωp‖ * ‖H ωp‖ ≤ ‖fC‖ * ‖hC‖ :=
        mul_le_mul (ContinuousMap.norm_coe_le_norm fC ωp) (ContinuousMap.norm_coe_le_norm hC ωp)
          (norm_nonneg _) (norm_nonneg _)
      exact le_trans (mul_le_mul hW1 hFH (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one)
        (le_of_eq (one_mul _)))
  have hint_rhs : Integrable (fun p : ({u : TorusSite m // u ∉ ΛT} → M.G) ×
      ({u : TorusSite m // u ∈ ΛT} → M.G) =>
      ((torusBoltzmannWeight M m β (fun u => Sum.elim p.1 p.2 (eSwap u)) : ℝ) : ℂ) *
        (finVolExpect M (dlrSubgraph M hβ Λ (periodicExtendTorus M m (fun u => Sum.elim p.1 p.2 (eSwap u)))) F *
          H (periodicExtendTorus M m (fun u => Sum.elim p.1 p.2 (eSwap u)))))
      ((M.productHaar _).prod (M.productHaar _)) :=
    Integrable.of_bound hcont_rhs.aestronglyMeasurable (‖fC‖ * ‖hC‖) (Filter.Eventually.of_forall fun p => by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hW_nn : 0 ≤ torusBoltzmannWeight M m β (fun u => Sum.elim p.1 p.2 (eSwap u)) := Real.exp_nonneg _
      rw [abs_of_nonneg hW_nn]
      have hW1 := (torusBoltzmannWeight_bounds M m hβ (fun u => Sum.elim p.1 p.2 (eSwap u))).2
      set ωp : LatticeConfig M.G := periodicExtendTorus M m (fun u => Sum.elim p.1 p.2 (eSwap u))
      have hEF : ‖finVolExpect M (dlrSubgraph M hβ Λ ωp) F‖ ≤ ‖fC‖ :=
        norm_finVolExpect_dlr_le M hβ Λ ωp F ‖fC‖ (norm_nonneg _) hF_cont.measurable
          (fun ω => ContinuousMap.norm_coe_le_norm fC ω)
      have hFH : ‖finVolExpect M (dlrSubgraph M hβ Λ ωp) F‖ * ‖H ωp‖ ≤ ‖fC‖ * ‖hC‖ :=
        mul_le_mul hEF (ContinuousMap.norm_coe_le_norm hC ωp) (norm_nonneg _) (norm_nonneg _)
      exact le_trans (mul_le_mul hW1 hFH (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one)
        (le_of_eq (one_mul _)))
  rw [integral_productHaar_sum M _ hint_lhs, integral_productHaar_sum M _ hint_rhs]
  congr 1; funext Vout
  have hL_in : (fun Vin : {u : TorusSite m // u ∈ ΛT} → M.G =>
      ((torusBoltzmannWeight M m β (fun u => Sum.elim Vout Vin (eSwap u)) : ℝ) : ℂ) *
        (F (periodicExtendTorus M m (fun u => Sum.elim Vout Vin (eSwap u))) *
          H (periodicExtendTorus M m (fun u => Sum.elim Vout Vin (eSwap u))))) =
      fun Vin => (((C_out Vout : ℝ) : ℂ) * H (baseCfg Vout)) *
        (((dlrBoltzmann M β Λ (baseCfg Vout) (fun y => Vin (eΛ y)) : ℝ) : ℂ) *
          F (dlrExtend M Λ (baseCfg Vout) (fun y => Vin (eΛ y)))) := by
    funext Vin
    rw [hmerge_swap Vout Vin, hW_factor Vin Vout, hF_ext Vin Vout, hH_indep Vin Vout,
      Complex.ofReal_mul]
    ring
  have hR_in : (fun Vin : {u : TorusSite m // u ∈ ΛT} → M.G =>
      ((torusBoltzmannWeight M m β (fun u => Sum.elim Vout Vin (eSwap u)) : ℝ) : ℂ) *
        (finVolExpect M (dlrSubgraph M hβ Λ (periodicExtendTorus M m (fun u => Sum.elim Vout Vin (eSwap u)))) F *
          H (periodicExtendTorus M m (fun u => Sum.elim Vout Vin (eSwap u))))) =
      fun Vin => (((C_out Vout : ℝ) : ℂ) * H (baseCfg Vout) *
          finVolExpect M (dlrSubgraph M hβ Λ (baseCfg Vout)) F) *
        ((dlrBoltzmann M β Λ (baseCfg Vout) (fun y => Vin (eΛ y)) : ℝ) : ℂ) := by
    funext Vin
    rw [hmerge_swap Vout Vin, hW_factor Vin Vout, hE_indep Vin Vout, hH_indep Vin Vout,
      Complex.ofReal_mul]
    ring
  rw [hL_in, hR_in, integral_const_mul, integral_const_mul]
  rw [integral_productHaar_comp_equiv M eΛ (fun η : {x // x ∈ Λ} → M.G =>
        ((dlrBoltzmann M β Λ (baseCfg Vout) η : ℝ) : ℂ) * F (dlrExtend M Λ (baseCfg Vout) η)),
      integral_productHaar_comp_equiv M eΛ (fun η : {x // x ∈ Λ} → M.G =>
        ((dlrBoltzmann M β Λ (baseCfg Vout) η : ℝ) : ℂ))]
  have hZ_cast : ∫ η : {x // x ∈ Λ} → M.G, ((dlrBoltzmann M β Λ (baseCfg Vout) η : ℝ) : ℂ)
      ∂(M.productHaar {x // x ∈ Λ}) = ((finVolZ M (dlrSubgraph M hβ Λ (baseCfg Vout)) : ℝ) : ℂ) := by
    have hW_cont : Continuous (dlrBoltzmann M β Λ (baseCfg Vout)) :=
      continuous_dlrBoltzmann_eta M β Λ (baseCfg Vout)
    set B0 : ℝ := Real.exp (2 * β * (M.repDim : ℝ) * ((Λ ∪ latticeBoundary Λ).card : ℝ))
    have hW_int : Integrable (dlrBoltzmann M β Λ (baseCfg Vout)) (M.productHaar {x // x ∈ Λ}) :=
      Integrable.of_bound hW_cont.aestronglyMeasurable B0 (Filter.Eventually.of_forall fun η => by
        rw [Real.norm_eq_abs, abs_of_nonneg (dlrBoltzmann_nonneg M β Λ (baseCfg Vout) η)]
        exact (dlrBoltzmann_bounds M hβ Λ (baseCfg Vout) η).2)
    rw [finVolZ_dlr_eq M hβ Λ (baseCfg Vout)]
    exact ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hW_int
  rw [hZ_cast, finVolExpect_dlr_eq M hβ Λ (baseCfg Vout) F]
  have hZ_ne : ((finVolZ M (dlrSubgraph M hβ Λ (baseCfg Vout)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (finVolZ_pos_dlr M hβ Λ (baseCfg Vout)))
  field_simp [hZ_ne]

/-- Concrete DLR probability kernel measure `K_Λ(ω)` on `LatticeConfig M.G`, built directly on `{x // x ∈ Λ} → M.G`. -/
private noncomputable def dlrKernelMeasure (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β)
    (Λ : Finset LatticeSite) (ω : LatticeConfig M.G) : Measure (LatticeConfig M.G) :=
  Measure.map (dlrExtend M Λ ω)
    ((M.productHaar {x // x ∈ Λ}).withDensity
      (fun η => ENNReal.ofReal (dlrBoltzmann M β Λ ω η / finVolZ M (dlrSubgraph M hβ Λ ω))))

private lemma dlrKernelMeasure_isProb (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β)
    (Λ : Finset LatticeSite) (ω : LatticeConfig M.G) :
    IsProbabilityMeasure (dlrKernelMeasure M hβ Λ ω) := by
  have hext_cont : Continuous (dlrExtend M Λ ω) := continuous_dlrExtend_eta M Λ ω
  have hZ : 0 < finVolZ M (dlrSubgraph M hβ Λ ω) := finVolZ_pos_dlr M hβ Λ ω
  have hW_cont : Continuous (dlrBoltzmann M β Λ ω) := continuous_dlrBoltzmann_eta M β Λ ω
  set B : ℝ := Real.exp (2 * β * (M.repDim : ℝ) * ((Λ ∪ latticeBoundary Λ).card : ℝ))
  have hdens_prob : IsProbabilityMeasure
      ((M.productHaar {x // x ∈ Λ}).withDensity
        (fun η => ENNReal.ofReal (dlrBoltzmann M β Λ ω η / finVolZ M (dlrSubgraph M hβ Λ ω)))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint : Integrable (fun η : {x // x ∈ Λ} → M.G =>
        dlrBoltzmann M β Λ ω η / finVolZ M (dlrSubgraph M hβ Λ ω)) (M.productHaar {x // x ∈ Λ}) :=
      Integrable.of_bound (hW_cont.div_const _).aestronglyMeasurable
        (B / finVolZ M (dlrSubgraph M hβ Λ ω)) (Filter.Eventually.of_forall fun η => by
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (dlrBoltzmann_nonneg M β Λ ω η) (le_of_lt hZ))]
          exact div_le_div_of_nonneg_right (dlrBoltzmann_bounds M hβ Λ ω η).2 (le_of_lt hZ))
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun η => div_nonneg (dlrBoltzmann_nonneg M β Λ ω η) (le_of_lt hZ)),
      integral_div, ← finVolZ_dlr_eq M hβ Λ ω, div_self (ne_of_gt hZ), ENNReal.ofReal_one]
  exact ⟨by
    unfold dlrKernelMeasure
    rw [Measure.map_apply hext_cont.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma measurable_dlrKernelMeasure (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β)
    (Λ : Finset LatticeSite) :
    Measurable (dlrKernelMeasure M hβ Λ) := by
  have hW_cont := continuous_dlrBoltzmann M β Λ
  have hext_cont := continuous_dlrExtend M Λ
  have hZ_cont := continuous_finVolZ_dlr M hβ Λ
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hfun : (fun ω : LatticeConfig M.G => dlrKernelMeasure M hβ Λ ω s) =
      fun ω => ∫⁻ η : {x // x ∈ Λ} → M.G,
        Set.indicator s (fun _ => (1 : ENNReal)) (dlrExtend M Λ ω η) *
        ENNReal.ofReal (dlrBoltzmann M β Λ ω η / finVolZ M (dlrSubgraph M hβ Λ ω))
        ∂(M.productHaar {x // x ∈ Λ}) := by
    funext ω
    unfold dlrKernelMeasure
    have hext_ω : Continuous (dlrExtend M Λ ω) := continuous_dlrExtend_eta M Λ ω
    rw [Measure.map_apply hext_ω.measurable hs,
      withDensity_apply _ (hext_ω.measurable hs),
      ← lintegral_indicator (hext_ω.measurable hs)]
    refine lintegral_congr fun η => ?_
    by_cases hmem : dlrExtend M Λ ω η ∈ s
    · simp [Set.indicator_of_mem, hmem]
    · simp [Set.indicator_of_notMem, hmem]
  rw [hfun]
  have hjoint : Measurable (fun p : LatticeConfig M.G × ({x // x ∈ Λ} → M.G) =>
      Set.indicator s (fun _ => (1 : ENNReal)) (dlrExtend M Λ p.1 p.2) *
      ENNReal.ofReal (dlrBoltzmann M β Λ p.1 p.2 / finVolZ M (dlrSubgraph M hβ Λ p.1))) :=
    ((measurable_const.indicator hs).comp hext_cont.measurable).mul
      ((hW_cont.measurable.div (hZ_cont.measurable.comp measurable_fst)).ennreal_ofReal)
  exact hjoint.lintegral_prod_right'

private lemma integral_dlrKernelMeasure_eq (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β)
    (Λ : Finset LatticeSite) (ω : LatticeConfig M.G)
    (F : LocalObs M.G) (hF_meas : Measurable F) :
    ∫ ω', F ω' ∂(dlrKernelMeasure M hβ Λ ω) = finVolExpect M (dlrSubgraph M hβ Λ ω) F := by
  rw [finVolExpect_dlr_eq M hβ Λ ω F]
  unfold dlrKernelMeasure
  have hext_cont : Continuous (dlrExtend M Λ ω) := continuous_dlrExtend_eta M Λ ω
  have hZ : 0 < finVolZ M (dlrSubgraph M hβ Λ ω) := finVolZ_pos_dlr M hβ Λ ω
  have hW_cont : Continuous (dlrBoltzmann M β Λ ω) := continuous_dlrBoltzmann_eta M β Λ ω
  rw [integral_map hext_cont.measurable.aemeasurable hF_meas.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul ((hW_cont.div_const _).measurable.ennreal_ofReal)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hfun : (fun η : {x // x ∈ Λ} → M.G =>
      (ENNReal.ofReal (dlrBoltzmann M β Λ ω η / finVolZ M (dlrSubgraph M hβ Λ ω))).toReal •
        F (dlrExtend M Λ ω η)) =
      fun η => ((finVolZ M (dlrSubgraph M hβ Λ ω) : ℝ) : ℂ)⁻¹ *
        (((dlrBoltzmann M β Λ ω η : ℝ) : ℂ) * F (dlrExtend M Λ ω η)) := by
    funext η
    rw [ENNReal.toReal_ofReal (div_nonneg (dlrBoltzmann_nonneg M β Λ ω η) (le_of_lt hZ)),
      Complex.real_smul, Complex.ofReal_div, div_eq_inv_mul]
    ring
  rw [hfun, integral_const_mul]

private lemma lintegral_dlrKernelMeasure_eq (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β)
    (Λ : Finset LatticeSite) (ω : LatticeConfig M.G)
    (g : LatticeConfig M.G → ℝ) (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    (C : ℝ) (hg_bdd : ∀ x, g x ≤ C) :
    (∫⁻ ω', ENNReal.ofReal (g ω') ∂(dlrKernelMeasure M hβ Λ ω)).toReal =
      (finVolExpect M (dlrSubgraph M hβ Λ ω) (fun x => (g x : ℂ))).re := by
  have : IsProbabilityMeasure (dlrKernelMeasure M hβ Λ ω) := dlrKernelMeasure_isProb M hβ Λ ω
  have hint : Integrable g (dlrKernelMeasure M hβ Λ ω) :=
    (integrable_const C).mono' hg_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn x)]; exact hg_bdd x)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hg_nn),
    ENNReal.toReal_ofReal (integral_nonneg hg_nn)]
  rw [← integral_dlrKernelMeasure_eq M hβ Λ ω (fun x => (g x : ℂ))
    (Complex.continuous_ofReal.measurable.comp hg_meas)]
  have hcomm := ContinuousLinearMap.integral_comp_comm Complex.reCLM
    (Complex.ofRealCLM.integrable_comp hint)
  have h1 : (∫ ω', (g ω' : ℂ) ∂(dlrKernelMeasure M hβ Λ ω)).re =
      Complex.reCLM (∫ ω', Complex.ofRealCLM (g ω') ∂(dlrKernelMeasure M hβ Λ ω)) := rfl
  rw [h1, ← hcomm]
  rfl

/-- Every even-square subsequential local limit is a DLR Gibbs state (`IsGibbsState`). -/
private lemma isGibbsState_of_evenSquareSubseqLimit (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β)
    {μ : Measure (LatticeConfig M.G)} [IsProbabilityMeasure μ]
    (hlim : IsEvenSquareSubseqLimit M β μ) :
    IsGibbsState M hβ μ := by
  rcases hlim with ⟨k, hk_pos, hk_mono, htendsto⟩
  refine ⟨inferInstance, ?_⟩
  intro Λ F H normF normH hF_meas hH_meas hF_bdd hH_bdd hH_out
  -- Step 1: DLR for continuous local F (on A) and continuous local H (on B disjoint from Λ)
  have hDLR_loc : ∀ (A B : Finset LatticeSite) (hDisj : Disjoint B Λ)
      (Fc Hc : LocalObs M.G),
      Continuous Fc → SupportedOn A Fc → Continuous Hc → SupportedOn B Hc →
      ∫ ω, Fc ω * Hc ω ∂μ = ∫ ω, finVolExpect M (dlrSubgraph M hβ Λ ω) Fc * Hc ω ∂μ := by
    intro A B hDisj Fc Hc hFc_cont hFcA hHc_cont hHcB
    have hT1 := tendsto_integral_continuous_of_subseqLimit M hβ hk_pos htendsto
      ⟨fun ω => Fc ω * Hc ω, hFc_cont.mul hHc_cont⟩
    have hT2 := tendsto_integral_continuous_of_subseqLimit M hβ hk_pos htendsto
      ⟨fun ω => finVolExpect M (dlrSubgraph M hβ Λ ω) Fc * Hc ω,
        (continuous_finVolExpect_dlr M hβ Λ Fc hFc_cont).mul hHc_cont⟩
    set S : Finset LatticeSite := A ∪ B ∪ Λ ∪ latticeBoundary Λ
    let Mmax : ℕ := S.sup (fun x : LatticeSite => max x.1.natAbs x.2.natAbs) + 2
    have hev : ∀ᶠ j in Filter.atTop,
        (have : NeZero (2 * k j) := ⟨by have := hk_pos j; omega⟩
         ∫ V : TorusConfig M (2 * k j),
           Fc (periodicExtendTorus M (2 * k j) V) * Hc (periodicExtendTorus M (2 * k j) V)
           ∂(torusGibbsMeasure M (2 * k j) β)) =
        (have : NeZero (2 * k j) := ⟨by have := hk_pos j; omega⟩
         ∫ V : TorusConfig M (2 * k j),
           finVolExpect M (dlrSubgraph M hβ Λ (periodicExtendTorus M (2 * k j) V)) Fc *
             Hc (periodicExtendTorus M (2 * k j) V)
           ∂(torusGibbsMeasure M (2 * k j) β)) := by
      rw [Filter.eventually_atTop]
      refine ⟨Mmax, fun j hj => ?_⟩
      have hkj : Mmax ≤ k j := le_trans hj (hk_mono.id_le j)
      exact torus_dlr_eq_continuous M hβ Λ A B hDisj Fc Hc hFc_cont hFcA hHc_cont hHcB
        (k j) (by omega) fun x hx => by
          have hle : max x.1.natAbs x.2.natAbs ≤
              S.sup (fun y : LatticeSite => max y.1.natAbs y.2.natAbs) :=
            Finset.le_sup (f := fun y : LatticeSite => max y.1.natAbs y.2.natAbs) hx
          have h1 : x.1.natAbs < k j := by omega
          have h2 : x.2.natAbs < k j := by omega
          exact ⟨by omega, by omega, by omega, by omega⟩
    exact tendsto_nhds_unique (hT1.congr' hev) hT2
  -- Step 2: Upgrade via Stone–Weierstrass to ALL continuous Fc and ALL continuous Hc with SupportedOutside Λ Hc
  have hDLR_cont : ∀ (Fc Hc : C(LatticeConfig M.G, ℂ)), SupportedOutside Λ Hc →
      ∫ ω, Fc ω * Hc ω ∂μ = ∫ ω, finVolExpect M (dlrSubgraph M hβ Λ ω) Fc * Hc ω ∂μ := by
    intro Fc Hc hHc_out
    let projOut : LatticeConfig M.G → ({x // x ∉ Λ} → M.G) := fun ω x => ω x.1
    let liftOut : ({x // x ∉ Λ} → M.G) → LatticeConfig M.G :=
      fun η x => if hx : x ∉ Λ then η ⟨x, hx⟩ else 1
    have hproj_cont : Continuous projOut := continuous_pi fun x => continuous_apply x.1
    have hlift_cont : Continuous liftOut :=
      continuous_pi fun x => by
        by_cases hx : x ∉ Λ
        · have hfun : (fun η : {y // y ∉ Λ} → M.G => liftOut η x) = fun η => η ⟨x, hx⟩ := by
            funext η; simp [liftOut, hx]
          rw [hfun]; exact continuous_apply (⟨x, hx⟩ : {y // y ∉ Λ})
        · have hfun : (fun η : {y // y ∉ Λ} → M.G => liftOut η x) = fun _ => 1 := by
            funext η; simp [liftOut, hx]
          rw [hfun]; exact continuous_const
    let hOut : C({x // x ∉ Λ} → M.G, ℂ) := ⟨fun η => Hc (liftOut η), Hc.continuous.comp hlift_cont⟩
    have hHc_eq : ∀ ω, Hc ω = hOut (projOut ω) := fun ω =>
      hHc_out ω (liftOut (projOut ω)) fun x hx => by simp [liftOut, projOut, hx]
    refine eq_of_forall_dist_le fun ε hε => ?_
    rw [dist_eq_norm]
    set Msum : ℝ := ‖Fc‖ + ‖Hc‖ + 1
    have hMsum_pos : 0 < Msum := by positivity
    set δ : ℝ := min 1 (ε / (4 * Msum))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
    obtain ⟨A, Gf, hGfA, hFG⟩ := exists_local_continuous_approx M LatticeSite Fc hδ_pos
    obtain ⟨sB, gOut, hgOutB, hHg⟩ := exists_local_continuous_approx M {x // x ∉ Λ} hOut hδ_pos
    let B : Finset LatticeSite := sB.image Subtype.val
    have hDisj : Disjoint B Λ := by
      rw [Finset.disjoint_left]
      intro x hxB
      rcases Finset.mem_image.mp hxB with ⟨y, _, rfl⟩
      exact y.2
    let Gh : C(LatticeConfig M.G, ℂ) := ⟨fun ω => gOut (projOut ω), gOut.continuous.comp hproj_cont⟩
    have hGhB : SupportedOn B Gh := fun ω₁ ω₂ h =>
      hgOutB (projOut ω₁) (projOut ω₂) fun y hy => h y.1 (Finset.mem_image_of_mem Subtype.val hy)
    have hH_Gh : ∀ ω, ‖Hc ω - Gh ω‖ < δ := fun ω => by
      rw [hHc_eq ω]; exact hHg (projOut ω)
    have hloc_eq := hDLR_loc A B hDisj Gf Gh Gf.continuous hGfA Gh.continuous hGhB
    have hGf_bdd : ∀ ω, ‖Gf ω‖ ≤ ‖Fc‖ + δ := fun ω => by
      have h1 := norm_sub_le (Fc ω) (Fc ω - Gf ω)
      simp only [sub_sub_cancel] at h1
      linarith [ContinuousMap.norm_coe_le_norm Fc ω, hFG ω]
    have hErr_lhs : ‖(∫ ω, Fc ω * Hc ω ∂μ) - (∫ ω, Gf ω * Gh ω ∂μ)‖ ≤
        δ * (‖Hc‖ + ‖Fc‖ + δ) := by
      have h1 : Integrable (fun ω => Fc ω * Hc ω) μ :=
        (Fc.continuous.mul Hc.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h2 : Integrable (fun ω => Gf ω * Gh ω) μ :=
        (Gf.continuous.mul Gh.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← integral_sub h1 h2]
      refine le_trans (norm_integral_le_integral_norm _) ?_
      have hle := integral_mono (h1.sub h2).norm (integrable_const (δ * (‖Hc‖ + ‖Fc‖ + δ))) fun ω => by
        change ‖Fc ω * Hc ω - Gf ω * Gh ω‖ ≤ δ * (‖Hc‖ + ‖Fc‖ + δ)
        have hsp : Fc ω * Hc ω - Gf ω * Gh ω = (Fc ω - Gf ω) * Hc ω + Gf ω * (Hc ω - Gh ω) := by ring
        rw [hsp]
        calc ‖(Fc ω - Gf ω) * Hc ω + Gf ω * (Hc ω - Gh ω)‖
            ≤ ‖Fc ω - Gf ω‖ * ‖Hc ω‖ + ‖Gf ω‖ * ‖Hc ω - Gh ω‖ := by
                rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
          _ ≤ δ * ‖Hc‖ + (‖Fc‖ + δ) * δ :=
                add_le_add
                  (mul_le_mul (le_of_lt (hFG ω)) (ContinuousMap.norm_coe_le_norm Hc ω) (norm_nonneg _) (le_of_lt hδ_pos))
                  (mul_le_mul (hGf_bdd ω) (le_of_lt (hH_Gh ω)) (norm_nonneg _) (by positivity))
          _ = δ * (‖Hc‖ + ‖Fc‖ + δ) := by ring
      simpa using hle
    have hErr_rhs : ‖(∫ ω, finVolExpect M (dlrSubgraph M hβ Λ ω) Fc * Hc ω ∂μ) -
        (∫ ω, finVolExpect M (dlrSubgraph M hβ Λ ω) Gf * Gh ω ∂μ)‖ ≤
        δ * (‖Hc‖ + ‖Fc‖ + δ) := by
      have h1 : Integrable (fun ω => finVolExpect M (dlrSubgraph M hβ Λ ω) Fc * Hc ω) μ :=
        ((continuous_finVolExpect_dlr M hβ Λ Fc Fc.continuous).mul Hc.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have h2 : Integrable (fun ω => finVolExpect M (dlrSubgraph M hβ Λ ω) Gf * Gh ω) μ :=
        ((continuous_finVolExpect_dlr M hβ Λ Gf Gf.continuous).mul Gh.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [← integral_sub h1 h2]
      refine le_trans (norm_integral_le_integral_norm _) ?_
      have hle := integral_mono (h1.sub h2).norm (integrable_const (δ * (‖Hc‖ + ‖Fc‖ + δ))) fun ω => by
        change ‖finVolExpect M (dlrSubgraph M hβ Λ ω) Fc * Hc ω -
            finVolExpect M (dlrSubgraph M hβ Λ ω) Gf * Gh ω‖ ≤ δ * (‖Hc‖ + ‖Fc‖ + δ)
        have hlin : finVolExpect M (dlrSubgraph M hβ Λ ω) Fc - finVolExpect M (dlrSubgraph M hβ Λ ω) Gf =
            finVolExpect M (dlrSubgraph M hβ Λ ω) (fun x => Fc x - Gf x) := by
          rw [finVolExpect_dlr_eq M hβ Λ ω Fc, finVolExpect_dlr_eq M hβ Λ ω Gf,
            finVolExpect_dlr_eq M hβ Λ ω (fun x => Fc x - Gf x)]
          set B0 : ℝ := Real.exp (2 * β * (M.repDim : ℝ) * ((Λ ∪ latticeBoundary Λ).card : ℝ))
          have hW_c : Continuous (dlrBoltzmann M β Λ ω) := continuous_dlrBoltzmann_eta M β Λ ω
          have hext_c : Continuous (dlrExtend M Λ ω) := continuous_dlrExtend_eta M Λ ω
          have hI1 : Integrable (fun η : {x // x ∈ Λ} → M.G =>
              ((dlrBoltzmann M β Λ ω η : ℝ) : ℂ) * Fc (dlrExtend M Λ ω η)) (M.productHaar {x // x ∈ Λ}) :=
            Integrable.of_bound ((Complex.continuous_ofReal.comp hW_c).mul (Fc.continuous.comp hext_c)).aestronglyMeasurable
              (B0 * ‖Fc‖) (Filter.Eventually.of_forall fun η => by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dlrBoltzmann_nonneg M β Λ ω η)]
                exact mul_le_mul (dlrBoltzmann_bounds M hβ Λ ω η).2 (ContinuousMap.norm_coe_le_norm Fc _) (norm_nonneg _) (Real.exp_nonneg _))
          have hI2 : Integrable (fun η : {x // x ∈ Λ} → M.G =>
              ((dlrBoltzmann M β Λ ω η : ℝ) : ℂ) * Gf (dlrExtend M Λ ω η)) (M.productHaar {x // x ∈ Λ}) :=
            Integrable.of_bound ((Complex.continuous_ofReal.comp hW_c).mul (Gf.continuous.comp hext_c)).aestronglyMeasurable
              (B0 * ‖Gf‖) (Filter.Eventually.of_forall fun η => by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dlrBoltzmann_nonneg M β Λ ω η)]
                exact mul_le_mul (dlrBoltzmann_bounds M hβ Λ ω η).2 (ContinuousMap.norm_coe_le_norm Gf _) (norm_nonneg _) (Real.exp_nonneg _))
          rw [← mul_sub, ← integral_sub hI1 hI2]
          congr 1; congr 1; funext η; ring
        have hE_diff : ‖finVolExpect M (dlrSubgraph M hβ Λ ω) Fc -
            finVolExpect M (dlrSubgraph M hβ Λ ω) Gf‖ ≤ δ := by
          rw [hlin]
          exact norm_finVolExpect_dlr_le M hβ Λ ω (fun x => Fc x - Gf x) δ (le_of_lt hδ_pos)
            (Fc.continuous.sub Gf.continuous).measurable (fun x => le_of_lt (hFG x))
        have hE_Gf : ‖finVolExpect M (dlrSubgraph M hβ Λ ω) Gf‖ ≤ ‖Fc‖ + δ :=
          norm_finVolExpect_dlr_le M hβ Λ ω Gf (‖Fc‖ + δ) (by positivity) Gf.continuous.measurable hGf_bdd
        have hsp : finVolExpect M (dlrSubgraph M hβ Λ ω) Fc * Hc ω -
            finVolExpect M (dlrSubgraph M hβ Λ ω) Gf * Gh ω =
            (finVolExpect M (dlrSubgraph M hβ Λ ω) Fc - finVolExpect M (dlrSubgraph M hβ Λ ω) Gf) * Hc ω +
            finVolExpect M (dlrSubgraph M hβ Λ ω) Gf * (Hc ω - Gh ω) := by ring
        rw [hsp]
        calc ‖(finVolExpect M (dlrSubgraph M hβ Λ ω) Fc - finVolExpect M (dlrSubgraph M hβ Λ ω) Gf) * Hc ω +
              finVolExpect M (dlrSubgraph M hβ Λ ω) Gf * (Hc ω - Gh ω)‖
            ≤ ‖finVolExpect M (dlrSubgraph M hβ Λ ω) Fc - finVolExpect M (dlrSubgraph M hβ Λ ω) Gf‖ * ‖Hc ω‖ +
              ‖finVolExpect M (dlrSubgraph M hβ Λ ω) Gf‖ * ‖Hc ω - Gh ω‖ := by
                rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
          _ ≤ δ * ‖Hc‖ + (‖Fc‖ + δ) * δ :=
                add_le_add
                  (mul_le_mul hE_diff (ContinuousMap.norm_coe_le_norm Hc ω) (norm_nonneg _) (le_of_lt hδ_pos))
                  (mul_le_mul hE_Gf (le_of_lt (hH_Gh ω)) (norm_nonneg _) (by positivity))
          _ = δ * (‖Hc‖ + ‖Fc‖ + δ) := by ring
      simpa using hle
    have htri : ‖(∫ ω, Fc ω * Hc ω ∂μ) - (∫ ω, finVolExpect M (dlrSubgraph M hβ Λ ω) Fc * Hc ω ∂μ)‖ ≤
        2 * (δ * (‖Hc‖ + ‖Fc‖ + δ)) := by
      have hsp : (∫ ω, Fc ω * Hc ω ∂μ) - (∫ ω, finVolExpect M (dlrSubgraph M hβ Λ ω) Fc * Hc ω ∂μ) =
          ((∫ ω, Fc ω * Hc ω ∂μ) - (∫ ω, Gf ω * Gh ω ∂μ)) -
          ((∫ ω, finVolExpect M (dlrSubgraph M hβ Λ ω) Fc * Hc ω ∂μ) -
            (∫ ω, finVolExpect M (dlrSubgraph M hβ Λ ω) Gf * Gh ω ∂μ)) := by rw [hloc_eq]; ring
      rw [hsp]
      linarith [norm_sub_le ((∫ ω, Fc ω * Hc ω ∂μ) - (∫ ω, Gf ω * Gh ω ∂μ))
        ((∫ ω, finVolExpect M (dlrSubgraph M hβ Λ ω) Fc * Hc ω ∂μ) -
          (∫ ω, finVolExpect M (dlrSubgraph M hβ Λ ω) Gf * Gh ω ∂μ))]
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_le2 : δ ≤ ε / (4 * Msum) := min_le_right _ _
    have hleM : ‖Hc‖ + ‖Fc‖ + δ ≤ Msum := by dsimp only [Msum]; linarith
    have hmul : 2 * (δ * (‖Hc‖ + ‖Fc‖ + δ)) ≤ 2 * (δ * Msum) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hleM (le_of_lt hδ_pos)) (by norm_num)
    have hmul2 : δ * (4 * Msum) ≤ ε := (le_div_iff₀ (by positivity)).mp hδ_le2
    linarith
  -- Step 3: μ.bind (dlrKernelMeasure M hβ Λ) = μ
  have hbind_prob : IsProbabilityMeasure (μ.bind (dlrKernelMeasure M hβ Λ)) := by
    have hK_meas := measurable_dlrKernelMeasure M hβ Λ
    constructor
    rw [Measure.bind_apply MeasurableSet.univ hK_meas.aemeasurable]
    have h1 : (fun ω => dlrKernelMeasure M hβ Λ ω Set.univ) = fun _ => (1 : ENNReal) := by
      funext ω
      have : IsProbabilityMeasure (dlrKernelMeasure M hβ Λ ω) := dlrKernelMeasure_isProb M hβ Λ ω
      exact measure_univ
    rw [h1, lintegral_const, measure_univ, one_mul]
  have hbind_eq : μ.bind (dlrKernelMeasure M hβ Λ) = μ := by
    have hK_meas := measurable_dlrKernelMeasure M hβ Λ
    have : BorelSpace (LatticeConfig M.G) := pi_borelSpace M LatticeSite
    have : TopologicalSpace.MetrizableSpace (LatticeConfig M.G) := pi_metrizableSpace M LatticeSite
    let P1 : ProbabilityMeasure (LatticeConfig M.G) := ⟨μ.bind (dlrKernelMeasure M hβ Λ), hbind_prob⟩
    let P2 : ProbabilityMeasure (LatticeConfig M.G) := ⟨μ, inferInstance⟩
    have htend : Filter.Tendsto (fun _ : ℕ => P1) Filter.atTop (nhds P2) := by
      rw [ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto]
      intro f
      have heq_l : ∫⁻ ω, (f ω : ENNReal) ∂(μ.bind (dlrKernelMeasure M hβ Λ)) =
          ∫⁻ ω, (f ω : ENNReal) ∂μ := by
        have hf_m : Measurable (fun ω : LatticeConfig M.G => (f ω : ENNReal)) :=
          ENNReal.continuous_coe.measurable.comp f.continuous.measurable
        rw [Measure.lintegral_bind hK_meas.aemeasurable hf_m.aemeasurable]
        let fR : C(LatticeConfig M.G, ℝ) := ⟨fun ω => (f ω : ℝ), NNReal.continuous_coe.comp f.continuous⟩
        let fC : C(LatticeConfig M.G, ℂ) := ⟨fun ω => ((f ω : ℝ) : ℂ), Complex.continuous_ofReal.comp fR.continuous⟩
        have hdlr1 := hDLR_cont fC (ContinuousMap.const _ (1 : ℂ)) (fun _ _ _ => rfl)
        simp only [ContinuousMap.const_apply, mul_one] at hdlr1
        have hfn_eq : (fun ω => ∫⁻ ω', (f ω' : ENNReal) ∂(dlrKernelMeasure M hβ Λ ω)) =
            fun ω => ENNReal.ofReal (finVolExpect M (dlrSubgraph M hβ Λ ω) fC).re := by
          funext ω
          have hfin : ∫⁻ ω', (f ω' : ENNReal) ∂(dlrKernelMeasure M hβ Λ ω) ≠ ⊤ := by
            have : IsProbabilityMeasure (dlrKernelMeasure M hβ Λ ω) := dlrKernelMeasure_isProb M hβ Λ ω
            have hle : ∫⁻ ω', (f ω' : ENNReal) ∂(dlrKernelMeasure M hβ Λ ω) ≤
                ∫⁻ _ω', ENNReal.ofReal ‖fR‖ ∂(dlrKernelMeasure M hβ Λ ω) :=
              lintegral_mono fun x => by
                rw [← ENNReal.ofReal_coe_nnreal]
                exact ENNReal.ofReal_le_ofReal (le_trans (le_abs_self _) (ContinuousMap.norm_coe_le_norm fR x))
            exact ne_of_lt (lt_of_le_of_lt hle (by simp))
          rw [← ENNReal.ofReal_toReal hfin]
          congr 1
          have hcoe : (fun ω' => (f ω' : ENNReal)) = fun ω' => ENNReal.ofReal (fR ω') := by
            funext ω'; exact (ENNReal.ofReal_coe_nnreal).symm
          rw [hcoe]
          exact lintegral_dlrKernelMeasure_eq M hβ Λ ω fR fR.continuous.measurable
            (fun x => NNReal.coe_nonneg (f x)) ‖fR‖
            (fun x => le_trans (le_abs_self _) (ContinuousMap.norm_coe_le_norm fR x))
        rw [hfn_eq]
        have hintE : Integrable (fun ω => (finVolExpect M (dlrSubgraph M hβ Λ ω) fC).re) μ :=
          (Complex.continuous_re.comp (continuous_finVolExpect_dlr M hβ Λ fC fC.continuous)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hnnE : ∀ ω, 0 ≤ (finVolExpect M (dlrSubgraph M hβ Λ ω) fC).re := fun ω => by
          change 0 ≤ (finVolExpect M (dlrSubgraph M hβ Λ ω) (fun x => (fR x : ℂ))).re
          rw [← lintegral_dlrKernelMeasure_eq M hβ Λ ω fR fR.continuous.measurable
            (fun x => NNReal.coe_nonneg (f x)) ‖fR‖
            (fun x => le_trans (le_abs_self _) (ContinuousMap.norm_coe_le_norm fR x))]
          exact ENNReal.toReal_nonneg
        rw [← ofReal_integral_eq_lintegral_ofReal hintE (Filter.Eventually.of_forall hnnE)]
        have hcommE := ContinuousLinearMap.integral_comp_comm Complex.reCLM
          ((continuous_finVolExpect_dlr M hβ Λ fC fC.continuous).integrable_of_hasCompactSupport
            (μ := μ) (HasCompactSupport.of_compactSpace _))
        have hcommF := ContinuousLinearMap.integral_comp_comm Complex.reCLM
          (fC.continuous.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _))
        have hE_eq : ∫ ω, (finVolExpect M (dlrSubgraph M hβ Λ ω) fC).re ∂μ = ∫ ω, fR ω ∂μ := by
          change ∫ ω, Complex.reCLM (finVolExpect M (dlrSubgraph M hβ Λ ω) fC) ∂μ = _
          rw [hcommE, ← hdlr1, ← hcommF]
          rfl
        rw [hE_eq, ofReal_integral_eq_lintegral_ofReal
          (fR.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (Filter.Eventually.of_forall fun x => NNReal.coe_nonneg (f x))]
        refine lintegral_congr fun x => ENNReal.ofReal_coe_nnreal
      change Filter.Tendsto (fun _ : ℕ => ∫⁻ ω, (f ω : ENNReal) ∂(μ.bind (dlrKernelMeasure M hβ Λ)))
        Filter.atTop (nhds (∫⁻ ω, (f ω : ENNReal) ∂μ))
      rw [heq_l]
      exact tendsto_const_nhds
    exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique tendsto_const_nhds htend)
  -- Step 4: L¹ contraction of finVolExpect under μ
  have hnormF_nn : 0 ≤ normF := le_trans (norm_nonneg (F (fun _ => 1))) (hF_bdd _)
  have hnormH_nn : 0 ≤ normH := le_trans (norm_nonneg (H (fun _ => 1))) (hH_bdd _)
  have hEF_meas : Measurable (fun ω => finVolExpect M (dlrSubgraph M hβ Λ ω) F) :=
    measurable_finVolExpect_dlr M hβ Λ F hF_meas
  have hE_L1_le : ∀ (G : C(LatticeConfig M.G, ℂ)),
      ∫ ω, ‖finVolExpect M (dlrSubgraph M hβ Λ ω) F - finVolExpect M (dlrSubgraph M hβ Λ ω) G‖ ∂μ ≤
        ∫ ω, ‖F ω - G ω‖ ∂μ := by
    intro G
    have hK_meas := measurable_dlrKernelMeasure M hβ Λ
    set Cdiff : ℝ := normF + ‖G‖
    have hdiff_bdd : ∀ ω, ‖F ω - G ω‖ ≤ Cdiff := fun ω =>
      le_trans (norm_sub_le _ _) (add_le_add (hF_bdd ω) (ContinuousMap.norm_coe_le_norm G ω))
    have hdiff_meas : Measurable (fun ω => ‖F ω - G ω‖) := (hF_meas.sub G.continuous.measurable).norm
    have hdiff_int : Integrable (fun ω => ‖F ω - G ω‖) μ :=
      (integrable_const Cdiff).mono' hdiff_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hdiff_bdd ω)
    let u : LatticeConfig M.G → ℝ := fun ω =>
      (∫⁻ ω', ENNReal.ofReal ‖F ω' - G ω'‖ ∂(dlrKernelMeasure M hβ Λ ω)).toReal
    have hu_meas : Measurable u := by
      have hW_cont := continuous_dlrBoltzmann M β Λ
      have hext_cont := continuous_dlrExtend M Λ
      have hZ_cont := continuous_finVolZ_dlr M hβ Λ
      have hrew : (fun ω => ∫⁻ ω', ENNReal.ofReal ‖F ω' - G ω'‖ ∂(dlrKernelMeasure M hβ Λ ω)) =
          fun ω => ∫⁻ η : {x // x ∈ Λ} → M.G,
            ENNReal.ofReal ‖F (dlrExtend M Λ ω η) - G (dlrExtend M Λ ω η)‖ *
            ENNReal.ofReal (dlrBoltzmann M β Λ ω η / finVolZ M (dlrSubgraph M hβ Λ ω))
            ∂(M.productHaar {x // x ∈ Λ}) := by
        funext ω
        unfold dlrKernelMeasure
        have hext_ω : Continuous (dlrExtend M Λ ω) := continuous_dlrExtend_eta M Λ ω
        have hW_ω : Continuous (dlrBoltzmann M β Λ ω) := continuous_dlrBoltzmann_eta M β Λ ω
        have h1_m : Measurable (fun η : {x // x ∈ Λ} → M.G =>
            ENNReal.ofReal ‖F (dlrExtend M Λ ω η) - G (dlrExtend M Λ ω η)‖) :=
          hdiff_meas.ennreal_ofReal.comp hext_ω.measurable
        rw [lintegral_map hdiff_meas.ennreal_ofReal hext_ω.measurable,
          lintegral_withDensity_eq_lintegral_mul _ (hW_ω.div_const _).measurable.ennreal_ofReal h1_m]
        refine lintegral_congr fun η => by simp only [Pi.mul_apply]; exact mul_comm _ _
      have hjoint : Measurable (fun p : LatticeConfig M.G × ({x // x ∈ Λ} → M.G) =>
          ENNReal.ofReal ‖F (dlrExtend M Λ p.1 p.2) - G (dlrExtend M Λ p.1 p.2)‖ *
          ENNReal.ofReal (dlrBoltzmann M β Λ p.1 p.2 / finVolZ M (dlrSubgraph M hβ Λ p.1))) :=
        (hdiff_meas.ennreal_ofReal.comp hext_cont.measurable).mul
          ((hW_cont.measurable.div (hZ_cont.measurable.comp measurable_fst)).ennreal_ofReal)
      have hm_lin : Measurable (fun ω => ∫⁻ ω', ENNReal.ofReal ‖F ω' - G ω'‖ ∂(dlrKernelMeasure M hβ Λ ω)) := by
        rw [hrew]; exact hjoint.lintegral_prod_right'
      exact ENNReal.measurable_toReal.comp hm_lin
    have hu_le : ∀ ω, u ω ≤ Cdiff := fun ω => by
      have : IsProbabilityMeasure (dlrKernelMeasure M hβ Λ ω) := dlrKernelMeasure_isProb M hβ Λ ω
      have h1 : ∫⁻ ω', ENNReal.ofReal ‖F ω' - G ω'‖ ∂(dlrKernelMeasure M hβ Λ ω) ≤ ENNReal.ofReal Cdiff := by
        calc ∫⁻ ω', ENNReal.ofReal ‖F ω' - G ω'‖ ∂(dlrKernelMeasure M hβ Λ ω)
            ≤ ∫⁻ _ω', ENNReal.ofReal Cdiff ∂(dlrKernelMeasure M hβ Λ ω) :=
                lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hdiff_bdd x)
          _ = ENNReal.ofReal Cdiff := by simp
      calc u ω ≤ (ENNReal.ofReal Cdiff).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
        _ = Cdiff := ENNReal.toReal_ofReal (by positivity)
    have hu_int : Integrable u μ :=
      (integrable_const Cdiff).mono' hu_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]; exact hu_le ω)
    have hu_eq : ∫ ω, u ω ∂μ = ∫ ω, ‖F ω - G ω‖ ∂μ := by
      have hl_bind : ∫⁻ ω, (∫⁻ ω', ENNReal.ofReal ‖F ω' - G ω'‖ ∂(dlrKernelMeasure M hβ Λ ω)) ∂μ =
          ∫⁻ ω, ENNReal.ofReal ‖F ω - G ω‖ ∂μ := by
        rw [← Measure.lintegral_bind hK_meas.aemeasurable hdiff_meas.ennreal_ofReal.aemeasurable,
          hbind_eq]
      have hu_fin : ∀ ω, ∫⁻ ω', ENNReal.ofReal ‖F ω' - G ω'‖ ∂(dlrKernelMeasure M hβ Λ ω) ≠ ⊤ := fun ω => by
        have : IsProbabilityMeasure (dlrKernelMeasure M hβ Λ ω) := dlrKernelMeasure_isProb M hβ Λ ω
        exact ne_of_lt (lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hdiff_bdd x)) (by simp))
      have hu_ofReal : (fun ω => ENNReal.ofReal (u ω)) =
          fun ω => ∫⁻ ω', ENNReal.ofReal ‖F ω' - G ω'‖ ∂(dlrKernelMeasure M hβ Λ ω) := by
        funext ω; exact ENNReal.ofReal_toReal (hu_fin ω)
      have hofReal_eq : ENNReal.ofReal (∫ ω, u ω ∂μ) = ENNReal.ofReal (∫ ω, ‖F ω - G ω‖ ∂μ) := by
        rw [ofReal_integral_eq_lintegral_ofReal hu_int (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg),
          ofReal_integral_eq_lintegral_ofReal hdiff_int (Filter.Eventually.of_forall fun _ => norm_nonneg _),
          hu_ofReal, hl_bind]
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => ENNReal.toReal_nonneg)
        (integral_nonneg fun _ => norm_nonneg _)).mp hofReal_eq
    have hint_lhs : Integrable (fun ω => ‖finVolExpect M (dlrSubgraph M hβ Λ ω) F -
        finVolExpect M (dlrSubgraph M hβ Λ ω) G‖) μ :=
      (integrable_const Cdiff).mono'
        (hEF_meas.sub (continuous_finVolExpect_dlr M hβ Λ G G.continuous).measurable).norm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact le_trans (norm_sub_le _ _) (add_le_add
            (norm_finVolExpect_dlr_le M hβ Λ ω F normF hnormF_nn hF_meas hF_bdd)
            (norm_finVolExpect_dlr_le M hβ Λ ω G ‖G‖ (norm_nonneg _) G.continuous.measurable
              (fun x => ContinuousMap.norm_coe_le_norm G x))))
    rw [← hu_eq]
    refine integral_mono hint_lhs hu_int fun ω => ?_
    have : IsProbabilityMeasure (dlrKernelMeasure M hβ Λ ω) := dlrKernelMeasure_isProb M hβ Λ ω
    rw [← integral_dlrKernelMeasure_eq M hβ Λ ω F hF_meas,
        ← integral_dlrKernelMeasure_eq M hβ Λ ω G G.continuous.measurable]
    have hF_int_K : Integrable F (dlrKernelMeasure M hβ Λ ω) :=
      (integrable_const normF).mono' hF_meas.aestronglyMeasurable (Filter.Eventually.of_forall hF_bdd)
    have hG_int_K : Integrable (fun x => G x) (dlrKernelMeasure M hβ Λ ω) :=
      G.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hF_int_K hG_int_K]
    refine le_trans (norm_integral_le_integral_norm _) ?_
    dsimp only [u]
    have hint_fg : Integrable (fun ω' : LatticeConfig M.G => ‖F ω' - G ω'‖) (dlrKernelMeasure M hβ Λ ω) :=
      (hF_int_K.sub hG_int_K).norm
    rw [← ofReal_integral_eq_lintegral_ofReal hint_fg
      (Filter.Eventually.of_forall fun _ => norm_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
  -- Step 5: DLR for bounded measurable F and continuous Hc with SupportedOutside Λ Hc
  have hDLR_F_meas : ∀ Hc : C(LatticeConfig M.G, ℂ), SupportedOutside Λ Hc →
      ∫ ω, F ω * Hc ω ∂μ = ∫ ω, finVolExpect M (dlrSubgraph M hβ Λ ω) F * Hc ω ∂μ := by
    intro Hc hHc_out
    refine eq_of_forall_dist_le fun ε hε => ?_
    rw [dist_eq_norm]
    set δ : ℝ := ε / (2 * (‖Hc‖ + 1))
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    obtain ⟨G, hG⟩ := exists_continuous_L1_approx_on_pi M LatticeSite μ F hF_meas normF hnormF_nn hF_bdd hδ_pos
    have hG_eq := hDLR_cont G Hc hHc_out
    have h1 : Integrable (fun ω => F ω * Hc ω) μ :=
      (integrable_const (normF * ‖Hc‖)).mono' (hF_meas.mul Hc.continuous.measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [norm_mul]; exact mul_le_mul (hF_bdd ω) (ContinuousMap.norm_coe_le_norm Hc ω) (norm_nonneg _) hnormF_nn)
    have h2 : Integrable (fun ω => G ω * Hc ω) μ :=
      (G.continuous.mul Hc.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hdiff_int : Integrable (fun ω => ‖F ω - G ω‖) μ :=
      (integrable_const (normF + ‖G‖)).mono' (hF_meas.sub G.continuous.measurable).norm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact le_trans (norm_sub_le _ _) (add_le_add (hF_bdd ω) (ContinuousMap.norm_coe_le_norm G ω)))
    have hL_err : ‖(∫ ω, F ω * Hc ω ∂μ) - (∫ ω, G ω * Hc ω ∂μ)‖ ≤ ‖Hc‖ * ∫ ω, ‖F ω - G ω‖ ∂μ := by
      rw [← integral_sub h1 h2]
      refine le_trans (norm_integral_le_integral_norm _) ?_
      rw [← integral_const_mul]
      refine integral_mono (h1.sub h2).norm (hdiff_int.const_mul _) fun ω => ?_
      change ‖F ω * Hc ω - G ω * Hc ω‖ ≤ ‖Hc‖ * ‖F ω - G ω‖
      rw [← sub_mul, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm Hc ω) (norm_nonneg _)
    have h3 : Integrable (fun ω => finVolExpect M (dlrSubgraph M hβ Λ ω) F * Hc ω) μ :=
      (integrable_const (normF * ‖Hc‖)).mono' (hEF_meas.mul Hc.continuous.measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [norm_mul]
          exact mul_le_mul (norm_finVolExpect_dlr_le M hβ Λ ω F normF hnormF_nn hF_meas hF_bdd)
            (ContinuousMap.norm_coe_le_norm Hc ω) (norm_nonneg _) hnormF_nn)
    have h4 : Integrable (fun ω => finVolExpect M (dlrSubgraph M hβ Λ ω) G * Hc ω) μ :=
      ((continuous_finVolExpect_dlr M hβ Λ G G.continuous).mul Hc.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hEdiff_int : Integrable (fun ω => ‖finVolExpect M (dlrSubgraph M hβ Λ ω) F -
        finVolExpect M (dlrSubgraph M hβ Λ ω) G‖) μ :=
      (integrable_const (normF + ‖G‖)).mono'
        (hEF_meas.sub (continuous_finVolExpect_dlr M hβ Λ G G.continuous).measurable).norm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact le_trans (norm_sub_le _ _) (add_le_add
            (norm_finVolExpect_dlr_le M hβ Λ ω F normF hnormF_nn hF_meas hF_bdd)
            (norm_finVolExpect_dlr_le M hβ Λ ω G ‖G‖ (norm_nonneg _) G.continuous.measurable
              (fun x => ContinuousMap.norm_coe_le_norm G x))))
    have hR_err : ‖(∫ ω, finVolExpect M (dlrSubgraph M hβ Λ ω) F * Hc ω ∂μ) -
        (∫ ω, finVolExpect M (dlrSubgraph M hβ Λ ω) G * Hc ω ∂μ)‖ ≤
        ‖Hc‖ * ∫ ω, ‖F ω - G ω‖ ∂μ := by
      rw [← integral_sub h3 h4]
      refine le_trans (norm_integral_le_integral_norm _) ?_
      have hle1 : ∫ ω, ‖finVolExpect M (dlrSubgraph M hβ Λ ω) F * Hc ω -
          finVolExpect M (dlrSubgraph M hβ Λ ω) G * Hc ω‖ ∂μ ≤
          ‖Hc‖ * ∫ ω, ‖finVolExpect M (dlrSubgraph M hβ Λ ω) F -
            finVolExpect M (dlrSubgraph M hβ Λ ω) G‖ ∂μ := by
        rw [← integral_const_mul]
        refine integral_mono (h3.sub h4).norm (hEdiff_int.const_mul _) fun ω => ?_
        change ‖finVolExpect M (dlrSubgraph M hβ Λ ω) F * Hc ω -
          finVolExpect M (dlrSubgraph M hβ Λ ω) G * Hc ω‖ ≤
          ‖Hc‖ * ‖finVolExpect M (dlrSubgraph M hβ Λ ω) F - finVolExpect M (dlrSubgraph M hβ Λ ω) G‖
        rw [← sub_mul, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm Hc ω) (norm_nonneg _)
      exact le_trans hle1 (mul_le_mul_of_nonneg_left (hE_L1_le G) (norm_nonneg _))
    have hsp : (∫ ω, F ω * Hc ω ∂μ) - (∫ ω, finVolExpect M (dlrSubgraph M hβ Λ ω) F * Hc ω ∂μ) =
        ((∫ ω, F ω * Hc ω ∂μ) - (∫ ω, G ω * Hc ω ∂μ)) -
        ((∫ ω, finVolExpect M (dlrSubgraph M hβ Λ ω) F * Hc ω ∂μ) -
          (∫ ω, finVolExpect M (dlrSubgraph M hβ Λ ω) G * Hc ω ∂μ)) := by rw [hG_eq]; ring
    rw [hsp]
    have htri := norm_sub_le ((∫ ω, F ω * Hc ω ∂μ) - (∫ ω, G ω * Hc ω ∂μ))
      ((∫ ω, finVolExpect M (dlrSubgraph M hβ Λ ω) F * Hc ω ∂μ) -
        (∫ ω, finVolExpect M (dlrSubgraph M hβ Λ ω) G * Hc ω ∂μ))
    have hmul_le : 2 * (‖Hc‖ * ∫ ω, ‖F ω - G ω‖ ∂μ) ≤ 2 * (‖Hc‖ * δ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_of_lt hG) (norm_nonneg _)) (by norm_num)
    have hfinal : 2 * (‖Hc‖ * δ) ≤ ε := by
      have h1 : 2 * (‖Hc‖ * δ) ≤ 2 * ((‖Hc‖ + 1) * δ) := by nlinarith
      have h2 : 2 * ((‖Hc‖ + 1) * δ) = ε := by dsimp only [δ]; field_simp [show (‖Hc‖ + 1 : ℝ) ≠ 0 by positivity]
      linarith
    linarith
  -- Step 6: L¹ approximation of H on {x // x ∉ Λ} → M.G!
  refine eq_of_forall_dist_le fun ε hε => ?_
  rw [dist_eq_norm]
  set δ : ℝ := ε / (2 * (normF + 1))
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  let projOut : LatticeConfig M.G → ({x // x ∉ Λ} → M.G) := fun ω x => ω x.1
  let liftOut : ({x // x ∉ Λ} → M.G) → LatticeConfig M.G :=
    fun η x => if hx : x ∉ Λ then η ⟨x, hx⟩ else 1
  have hproj_cont : Continuous projOut := continuous_pi fun x => continuous_apply x.1
  have hlift_meas : Measurable liftOut :=
    measurable_pi_iff.mpr fun x => by
      by_cases hx : x ∉ Λ
      · have hfun : (fun η : {y // y ∉ Λ} → M.G => liftOut η x) = fun η => η ⟨x, hx⟩ := by
          funext η; simp [liftOut, hx]
        rw [hfun]; exact measurable_pi_apply (⟨x, hx⟩ : {y // y ∉ Λ})
      · have hfun : (fun η : {y // y ∉ Λ} → M.G => liftOut η x) = fun _ => 1 := by
          funext η; simp [liftOut, hx]
        rw [hfun]; exact measurable_const
  let hOut : ({x // x ∉ Λ} → M.G) → ℂ := fun η => H (liftOut η)
  have hhOut_meas : Measurable hOut := hH_meas.comp hlift_meas
  have hH_eq : ∀ ω, H ω = hOut (projOut ω) := fun ω =>
    hH_out ω (liftOut (projOut ω)) fun x hx => by simp [liftOut, projOut, hx]
  let νOut : Measure ({x // x ∉ Λ} → M.G) := Measure.map projOut μ
  have : IsProbabilityMeasure νOut :=
    ⟨by rw [Measure.map_apply hproj_cont.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  obtain ⟨gOut, hgOut⟩ := exists_continuous_L1_approx_on_pi M {x // x ∉ Λ} νOut hOut hhOut_meas
    normH hnormH_nn (fun η => hH_bdd (liftOut η)) hδ_pos
  let Hc : C(LatticeConfig M.G, ℂ) := ⟨fun ω => gOut (projOut ω), gOut.continuous.comp hproj_cont⟩
  have hHc_out : SupportedOutside Λ Hc := fun ω₁ ω₂ h =>
    congrArg gOut (funext fun x => h x.1 x.2)
  have hH_L1 : ∫ ω, ‖H ω - Hc ω‖ ∂μ < δ := by
    have hmeas_n : Measurable (fun η : {x // x ∉ Λ} → M.G => ‖hOut η - gOut η‖) :=
      (hhOut_meas.sub gOut.continuous.measurable).norm
    have heq : ∫ ω, ‖H ω - Hc ω‖ ∂μ = ∫ η, ‖hOut η - gOut η‖ ∂νOut := by
      rw [integral_map hproj_cont.measurable.aemeasurable hmeas_n.aestronglyMeasurable]
      congr 1; funext ω; rw [hH_eq ω]; rfl
    rw [heq]; exact hgOut
  have hHc_eq := hDLR_F_meas Hc hHc_out
  have h1 : Integrable (fun ω => F ω * H ω) μ :=
    (integrable_const (normF * normH)).mono' (hF_meas.mul hH_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [norm_mul]; exact mul_le_mul (hF_bdd ω) (hH_bdd ω) (norm_nonneg _) hnormF_nn)
  have h2 : Integrable (fun ω => F ω * Hc ω) μ :=
    (integrable_const (normF * ‖Hc‖)).mono' (hF_meas.mul Hc.continuous.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [norm_mul]; exact mul_le_mul (hF_bdd ω) (ContinuousMap.norm_coe_le_norm Hc ω) (norm_nonneg _) hnormF_nn)
  have h3 : Integrable (fun ω => finVolExpect M (dlrSubgraph M hβ Λ ω) F * H ω) μ :=
    (integrable_const (normF * normH)).mono' (hEF_meas.mul hH_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [norm_mul]
        exact mul_le_mul (norm_finVolExpect_dlr_le M hβ Λ ω F normF hnormF_nn hF_meas hF_bdd)
          (hH_bdd ω) (norm_nonneg _) hnormF_nn)
  have h4 : Integrable (fun ω => finVolExpect M (dlrSubgraph M hβ Λ ω) F * Hc ω) μ :=
    (integrable_const (normF * ‖Hc‖)).mono' (hEF_meas.mul Hc.continuous.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [norm_mul]
        exact mul_le_mul (norm_finVolExpect_dlr_le M hβ Λ ω F normF hnormF_nn hF_meas hF_bdd)
          (ContinuousMap.norm_coe_le_norm Hc ω) (norm_nonneg _) hnormF_nn)
  have hHdiff_int : Integrable (fun ω => ‖H ω - Hc ω‖) μ :=
    (integrable_const (normH + ‖Hc‖)).mono' (hH_meas.sub Hc.continuous.measurable).norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact le_trans (norm_sub_le _ _) (add_le_add (hH_bdd ω) (ContinuousMap.norm_coe_le_norm Hc ω)))
  have hL_err : ‖(∫ ω, F ω * H ω ∂μ) - (∫ ω, F ω * Hc ω ∂μ)‖ ≤ normF * ∫ ω, ‖H ω - Hc ω‖ ∂μ := by
    rw [← integral_sub h1 h2]
    refine le_trans (norm_integral_le_integral_norm _) ?_
    rw [← integral_const_mul]
    refine integral_mono (h1.sub h2).norm (hHdiff_int.const_mul _) fun ω => ?_
    change ‖F ω * H ω - F ω * Hc ω‖ ≤ normF * ‖H ω - Hc ω‖
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_right (hF_bdd ω) (norm_nonneg _)
  have hR_err : ‖(∫ ω, finVolExpect M (dlrSubgraph M hβ Λ ω) F * H ω ∂μ) -
      (∫ ω, finVolExpect M (dlrSubgraph M hβ Λ ω) F * Hc ω ∂μ)‖ ≤
      normF * ∫ ω, ‖H ω - Hc ω‖ ∂μ := by
    rw [← integral_sub h3 h4]
    refine le_trans (norm_integral_le_integral_norm _) ?_
    rw [← integral_const_mul]
    refine integral_mono (h3.sub h4).norm (hHdiff_int.const_mul _) fun ω => ?_
    change ‖finVolExpect M (dlrSubgraph M hβ Λ ω) F * H ω -
      finVolExpect M (dlrSubgraph M hβ Λ ω) F * Hc ω‖ ≤ normF * ‖H ω - Hc ω‖
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (norm_finVolExpect_dlr_le M hβ Λ ω F normF hnormF_nn hF_meas hF_bdd) (norm_nonneg _)
  have hsp : (∫ ω, F ω * H ω ∂μ) - (∫ ω, finVolExpect M (dlrSubgraph M hβ Λ ω) F * H ω ∂μ) =
      ((∫ ω, F ω * H ω ∂μ) - (∫ ω, F ω * Hc ω ∂μ)) -
      ((∫ ω, finVolExpect M (dlrSubgraph M hβ Λ ω) F * H ω ∂μ) -
        (∫ ω, finVolExpect M (dlrSubgraph M hβ Λ ω) F * Hc ω ∂μ)) := by rw [hHc_eq]; ring
  rw [hsp]
  have htri := norm_sub_le ((∫ ω, F ω * H ω ∂μ) - (∫ ω, F ω * Hc ω ∂μ))
    ((∫ ω, finVolExpect M (dlrSubgraph M hβ Λ ω) F * H ω ∂μ) -
      (∫ ω, finVolExpect M (dlrSubgraph M hβ Λ ω) F * Hc ω ∂μ))
  have hmul_le : 2 * (normF * ∫ ω, ‖H ω - Hc ω‖ ∂μ) ≤ 2 * (normF * δ) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_of_lt hH_L1) hnormF_nn) (by norm_num)
  have hfinal : 2 * (normF * δ) ≤ ε := by
    have h1 : 2 * (normF * δ) ≤ 2 * ((normF + 1) * δ) := by nlinarith
    have h2 : 2 * ((normF + 1) * δ) = ε := by dsimp only [δ]; field_simp [show (normF + 1 : ℝ) ≠ 0 by positivity]
    linarith
  linarith

/-- Second part: Every even-square subsequential local limit defines an `RPState M β`,
and at every `β > 0` at least one such limit exists. -/
private lemma rpstate_of_evenSquareSubseqLimit (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β)
    (μ : Measure (LatticeConfig M.G)) (hlim : IsEvenSquareSubseqLimit M β μ) :
    ∃ r : RPState M β, r.measure = μ := by
  have : IsProbabilityMeasure μ := isProb_of_evenSquareSubseqLimit M hβ hlim
  have htrans : IsTranslationInvariant M μ := transInv_of_evenSquareSubseqLimit M hβ hlim
  have hrefl : Measure.map siteReflect μ = μ := siteReflectInv_of_evenSquareSubseqLimit M hβ hlim
  have hrp := rp_of_evenSquareSubseqLimit M hβ hlim htrans hrefl
  have hgibbs : IsGibbsState M hβ μ := isGibbsState_of_evenSquareSubseqLimit M hβ hlim
  exact ⟨{
    hβ := hβ
    measure := μ
    gibbs := hgibbs
    transInv := htrans
    siteReflectInv := hrefl
    siteRP := hrp.1
    bondRP := hrp.2
  }, rfl⟩

/-- Model Application 3: Proof of `model_rpstate_and_effective_types_application`
given `IsSimpleNonAbelianModel M` and the compact-group tensor-power theorem in
`GeneralCompactGroupFacts` (Part B, even-square `RPState` existence and universal limit
inclusion, is unconditional from the eligible lattice setup; Part A uses
`G_grp.brauer_burnside_compact M`). -/
public theorem model_rpstate_and_effective_types_application_proof (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M) (G_grp : GeneralCompactGroupFacts) :
    Nonempty (EffectiveTypesExternalInputs M) ∧
    (∀ β > 0,
      (∃ μ : RPState M β, IsEvenSquareSubseqLimit M β μ.measure) ∧
      (∀ μ : Measure (LatticeConfig M.G), IsEvenSquareSubseqLimit M β μ →
        ∃ r : RPState M β, r.measure = μ)) := by
  refine ⟨model_effective_types_application_proof M hM G_grp, ?_⟩
  intro β hβ
  have hβ_nn : 0 ≤ β := le_of_lt hβ
  refine ⟨?_, fun μ hlim => rpstate_of_evenSquareSubseqLimit M hβ_nn μ hlim⟩
  obtain ⟨μ, hlim⟩ := exists_even_square_subseq_limit M hβ_nn
  obtain ⟨r, hr⟩ := rpstate_of_evenSquareSubseqLimit M hβ_nn μ hlim
  exact ⟨r, hr.symm ▸ hlim⟩

end PCMMassGap.Proofs
