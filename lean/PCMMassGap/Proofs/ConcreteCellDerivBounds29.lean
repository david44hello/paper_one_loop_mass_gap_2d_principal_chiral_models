-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.CellSubcellDecomp
public import PCMMassGap.Proofs.CellDisintegration
public import PCMMassGap.Proofs.RingGaussianBridge
public import PCMMassGap.Proofs.ConcreteScoreDeriv
public import PCMMassGap.Proofs.ConcreteJointScore
public import PCMMassGap.Proofs.ConcreteScoreAlgebra29
public import PCMMassGap.Proofs.ConcreteEqDerivAndCellBounds29
public import PCMMassGap.Proofs.ConcreteSmoothPoly29
public import PCMMassGap.Proofs.ConcreteCellResiduals29
public import PCMMassGap.Proofs.CellSqrtAndNoise

/-!
# Section 2.1–2.2 Constant-Rotation Commutator Cancellation, Subcell Disintegration of `j(F)` & Concrete `eq:warduse`

Proves directly in Lean, with ZERO extra assumptions:
1. **Constant-rotation orthogonal conjugation & interior-subcell commutator cancellation (`v1.tex:397–405`):**
   - `adConjMat` & `adConjMat_orth`: exact orthogonal `(2 * M.dim) × (2 * M.dim)` matrix
     representing `X ↦ ρ(g) X ρ(g)ᴴ` in an orthonormal Lie basis `T`.
   - `cellHessianMat_leftRotCellData`: `cellHessianMat M (leftRotCellData C₀ g) T = O * H_c * Oᵀ`.
   - `subcellHessianDeriv_constRot_eq_comm`: on every interior subcell `c` (`interiorSubcell L c`),
     `∂_{U₀} H_c = [adMatrix M T U₀, H_c]`.
   - `ringDeriv_sub` & `subcellSqrtResidual_interior_frob_le`:
     `4 * ‖E_c(u)‖_HS² ≤ ‖∂_{u - u_anc c} H_c‖_HS²` on every interior subcell `c`!
2. **Exact subcell disintegration of `ringFieldCurrent` & `[Liu, Prop. 5.1]` `L¹` bound (`v1.tex:259`):**
   - `pinnedCellCurrentOfField_subcell_avg`: exact subcell sum decomposition of `X_{RL}(F)`.
   - `ringExpect_ringFieldCurrent_eq_pinnedCellExpect`:
     `ringExpect M C (ringFieldCurrent M C F₁ F₂) = pinnedCellExpect M C (pinnedCellCurrentOfField M C F₁ F₂)`.
   - `abs_ringExpect_ringFieldCurrent_le_of_liu_5_1`:
     `|E_ring[j(F)]| ≤ C_1 (1 + β M.repDim) log(2 + R L) N₁(F)` directly from `LiuPinnedCellInputs.liu_prop_5_1` (`p = 1`).
3. **Concrete `eq:warduse` Upper Bound (`abs_integral_score_mul_jointCurrentOfField_sub_contact_le`, `v1.tex:264–283`):**
   combines `ConcreteSmoothPoly29.integral_score_mul_jointCurrentOfField_eq`,
   `abs_ringExpect_ringFieldCurrent_le_of_liu_5_1`, and `abs_pinnedCellFieldHessianBilin_le_of_liu_5_1`
   to bound `|E[Z(u) J(G)] - (h + 1) L⁻² ∑_c ⟨dSu_anc c, G_anc c⟩|` directly by
   `C₁ (1 + β d) log(2 + RL) N₁(B_u G)` plus the subcell-oscillation Hessian error!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### 1. Orthogonal Conjugation `adConjMat` & Interior-Subcell Commutator Identity (`v1.tex:397–405`) -/

/-- Block-diagonal `(2 * M.dim) × (2 * M.dim)` real matrix representing `X ↦ ρ(g) X ρ(g)ᴴ` on
both spatial columns `μ ∈ Fin 2` in an orthonormal Lie basis `T`. -/
noncomputable def adConjMat (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (g : M.G) :
    Matrix (Fin (2 * M.dim)) (Fin (2 * M.dim)) ℝ :=
  Matrix.of fun i j =>
    let pi := finProdFinEquiv.symm i
    let pj := finProdFinEquiv.symm j
    if pi.1 = pj.1 then frobInner (T pi.2) (M.ρ g * T pj.2 * (M.ρ g)ᴴ) else 0

private lemma rho_mul_conj_isInLieAlg (M : PCMGroupRep) (g : M.G)
    {X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hX : IsInLieAlg M X) :
    IsInLieAlg M (M.ρ g * X * (M.ρ g)ᴴ) := by
  have hU1 : (M.ρ g)ᴴ * M.ρ g = 1 := M.ρ_unitary g
  have hU2 : M.ρ g * (M.ρ g)ᴴ = 1 := by
    have hmem : M.ρ g ∈ Matrix.unitaryGroup (Fin M.repDim) ℂ :=
      Matrix.mem_unitaryGroup_iff'.mpr hU1
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hmem
  refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hX.1, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · intro t
    obtain ⟨h, hh⟩ := hX.2 t
    refine ⟨g * h * g⁻¹, ?_⟩
    have hinv : M.ρ g⁻¹ = (M.ρ g)ᴴ := by
      have h1 : M.ρ g⁻¹ * M.ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      calc M.ρ g⁻¹ = M.ρ g⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = M.ρ g⁻¹ * (M.ρ g * (M.ρ g)ᴴ) := by rw [hU2]
        _ = (M.ρ g⁻¹ * M.ρ g) * (M.ρ g)ᴴ := by rw [Matrix.mul_assoc]
        _ = (M.ρ g)ᴴ := by rw [h1, Matrix.one_mul]
    rw [map_mul, map_mul, hinv, hh]
    have hsm : (t : ℂ) • (M.ρ g * X * (M.ρ g)ᴴ) =
        M.ρ g * ((t : ℂ) • X) * (M.ρ g)ᴴ := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hsm]
    -- `exp(U A U⁻¹) = U exp(A) U⁻¹` via `Matrix.exp_units_conj`
    let u : (Matrix (Fin M.repDim) (Fin M.repDim) ℂ)ˣ :=
      ⟨M.ρ g, (M.ρ g)ᴴ, hU2, hU1⟩
    have hconj := Matrix.exp_units_conj u ((t : ℂ) • X)
    exact hconj.symm

private lemma frobInner_conj_rho (M : PCMGroupRep) (g : M.G)
    (A B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    frobInner (M.ρ g * A * (M.ρ g)ᴴ) (M.ρ g * B * (M.ρ g)ᴴ) = frobInner A B := by
  have hU1 : (M.ρ g)ᴴ * M.ρ g = 1 := M.ρ_unitary g
  have hU2 : M.ρ g * (M.ρ g)ᴴ = 1 := by
    have hmem : M.ρ g ∈ Matrix.unitaryGroup (Fin M.repDim) ℂ :=
      Matrix.mem_unitaryGroup_iff'.mpr hU1
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hmem
  unfold frobInner
  have htr : ((M.ρ g * A * (M.ρ g)ᴴ)ᴴ * (M.ρ g * B * (M.ρ g)ᴴ)).trace = (Aᴴ * B).trace := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (M.ρ g * (Aᴴ * (M.ρ g)ᴴ) * (M.ρ g * B * (M.ρ g)ᴴ)).trace
        = (M.ρ g * Aᴴ * ((M.ρ g)ᴴ * M.ρ g) * B * (M.ρ g)ᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (M.ρ g * Aᴴ * B * (M.ρ g)ᴴ).trace := by rw [hU1, Matrix.mul_one]
      _ = ((M.ρ g)ᴴ * (M.ρ g * Aᴴ * B)).trace := Matrix.trace_mul_comm _ _
      _ = (((M.ρ g)ᴴ * M.ρ g) * Aᴴ * B).trace := by simp only [Matrix.mul_assoc]
      _ = (Aᴴ * B).trace := by rw [hU1, Matrix.one_mul]
  rw [htr]

private lemma frobInner_adj_rho (M : PCMGroupRep) (g : M.G)
    (A B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    frobInner A (M.ρ g * B * (M.ρ g)ᴴ) = frobInner ((M.ρ g)ᴴ * A * M.ρ g) B := by
  have hU1 : (M.ρ g)ᴴ * M.ρ g = 1 := M.ρ_unitary g
  have hU2 : M.ρ g * (M.ρ g)ᴴ = 1 := by
    have hmem : M.ρ g ∈ Matrix.unitaryGroup (Fin M.repDim) ℂ :=
      Matrix.mem_unitaryGroup_iff'.mpr hU1
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hmem
  have h1 := frobInner_conj_rho M g ((M.ρ g)ᴴ * A * M.ρ g) B
  have hA : M.ρ g * ((M.ρ g)ᴴ * A * M.ρ g) * (M.ρ g)ᴴ = A := by
    calc _ = (M.ρ g * (M.ρ g)ᴴ) * A * (M.ρ g * (M.ρ g)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
  rw [hA] at h1
  exact h1

private lemma expand_in_span_basis (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    {Y : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hY : Y ∈ Submodule.span ℝ (Set.range T)) :
    Y = ∑ a : Fin M.dim, ((frobInner (T a) Y : ℝ) : ℂ) • T a := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
  · rintro _ ⟨a, rfl⟩
    symm; rw [Finset.sum_eq_single a]
    · simp [horth a a]
    · intro b _ hba; simp [horth b a, hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · symm; refine Finset.sum_eq_zero fun a _ => ?_
    have hz : frobInner (T a) 0 = 0 := by unfold frobInner; simp
    simp [hz]
  · intro x y _ _ ihx ihy
    conv_lhs => rw [ihx, ihy]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hadd : frobInner (T a) (x + y) = frobInner (T a) x + frobInner (T a) y := by
      unfold frobInner; rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    rw [hadd, Complex.ofReal_add, add_smul]
  · intro r x _ ihx
    conv_lhs => rw [ihx]
    change (r : ℂ) • ∑ a : Fin M.dim, ((frobInner (T a) x : ℝ) : ℂ) • T a =
      ∑ a : Fin M.dim, ((frobInner (T a) ((r : ℂ) • x) : ℝ) : ℂ) • T a
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hsm : frobInner (T a) ((r : ℂ) • x) = r * frobInner (T a) x := by
      unfold frobInner
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hsm, Complex.ofReal_mul, smul_smul]

/-- `adConjMat M T g` is orthogonal (`Oᵀ O = 1` and `O Oᵀ = 1`) for EVERY `g : M.G`! -/
public lemma adConjMat_orth (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
      X ∈ Submodule.span ℝ (Set.range T))
    (g : M.G) :
    (adConjMat M T g)ᵀ * adConjMat M T g = 1 ∧
    adConjMat M T g * (adConjMat M T g)ᵀ = 1 := by
  have hT_lie : ∀ a, IsInLieAlg M (T a) := fun a => ⟨hskew a, hexp a⟩
  have hconj_span : ∀ a, M.ρ g * T a * (M.ρ g)ᴴ ∈ Submodule.span ℝ (Set.range T) := fun a =>
    let h := rho_mul_conj_isInLieAlg M g (hT_lie a)
    hspan _ h.1 h.2
  have hconj_inv_span : ∀ a, (M.ρ g)ᴴ * T a * M.ρ g ∈ Submodule.span ℝ (Set.range T) := fun a => by
    have hinv : M.ρ g⁻¹ = (M.ρ g)ᴴ := by
      have hU2 : M.ρ g * (M.ρ g)ᴴ = 1 := by
        have hmem : M.ρ g ∈ Matrix.unitaryGroup (Fin M.repDim) ℂ :=
          Matrix.mem_unitaryGroup_iff'.mpr (M.ρ_unitary g)
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hmem
      have h1 : M.ρ g⁻¹ * M.ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      calc M.ρ g⁻¹ = M.ρ g⁻¹ * (M.ρ g * (M.ρ g)ᴴ) := by rw [hU2, Matrix.mul_one]
        _ = (M.ρ g⁻¹ * M.ρ g) * (M.ρ g)ᴴ := by rw [Matrix.mul_assoc]
        _ = (M.ρ g)ᴴ := by rw [h1, Matrix.one_mul]
    have h2 : M.ρ g⁻¹ * T a * (M.ρ g⁻¹)ᴴ = (M.ρ g)ᴴ * T a * M.ρ g := by
      rw [hinv, Matrix.conjTranspose_conjTranspose]
    rw [← h2]
    let h := rho_mul_conj_isInLieAlg M g⁻¹ (hT_lie a)
    exact hspan _ h.1 h.2
  have hparseval : ∀ (X Y : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      X ∈ Submodule.span ℝ (Set.range T) →
      (∑ c : Fin M.dim, frobInner (T c) X * frobInner (T c) Y) = frobInner X Y := by
    intro X Y hX
    conv_rhs => rw [expand_in_span_basis M T horth hX]
    unfold frobInner
    rw [Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, Complex.star_def,
      Complex.conj_ofReal, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hinner_comm : ∀ A B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ, frobInner A B = frobInner B A := by
    intro A B; unfold frobInner
    have h := Matrix.trace_conjTranspose (Aᴴ * B)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h
    have hre := congrArg Complex.re h
    simpa [Complex.star_def] using hre.symm
  constructor
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Matrix.transpose_apply, adConjMat, Matrix.of_apply, Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    have hrow : ∀ μ : Fin 2,
        (∑ c : Fin M.dim,
          (if μ = (finProdFinEquiv.symm i).1 then frobInner (T c) (M.ρ g * T (finProdFinEquiv.symm i).2 * (M.ρ g)ᴴ) else 0) *
          (if μ = (finProdFinEquiv.symm j).1 then frobInner (T c) (M.ρ g * T (finProdFinEquiv.symm j).2 * (M.ρ g)ᴴ) else 0)) =
        if μ = (finProdFinEquiv.symm i).1 ∧ μ = (finProdFinEquiv.symm j).1 then
          if (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2 then 1 else 0
        else 0 := by
      intro μ
      by_cases h1 : μ = (finProdFinEquiv.symm i).1 <;> by_cases h2 : μ = (finProdFinEquiv.symm j).1
      · simp_rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (And.intro h1 h2)]
        rw [hparseval _ _ (hconj_span _), frobInner_conj_rho, horth]
      · simp_rw [ite_eq_left h1, ite_eq_right h2, mul_zero, Finset.sum_const_zero]
        rw [ite_eq_right (fun h => h2 h.2)]
      · simp_rw [ite_eq_right h1, zero_mul, Finset.sum_const_zero]
        rw [ite_eq_right (fun h => h1 h.1)]
      · simp_rw [ite_eq_right h1, zero_mul, Finset.sum_const_zero]
        rw [ite_eq_right (fun h => h1 h.1)]
    simp_rw [hrow]
    by_cases hij : i = j
    · subst hij
      simp only [and_self, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
    · have hpne : finProdFinEquiv.symm i ≠ finProdFinEquiv.symm j := fun h => hij (finProdFinEquiv.symm.injective h)
      rw [ite_eq_right hij]
      by_cases hμ : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
      · have hcne : (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 := fun hc =>
          hpne (Prod.ext hμ hc)
        simp only [ite_eq_right hcne, ite_self, Finset.sum_const_zero]
      · refine Finset.sum_eq_zero fun μ _ => ?_
        rw [ite_eq_right (fun h => hμ (h.1.symm.trans h.2))]
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Matrix.transpose_apply, adConjMat, Matrix.of_apply, Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    have hrow : ∀ μ : Fin 2,
        (∑ c : Fin M.dim,
          (if (finProdFinEquiv.symm i).1 = μ then frobInner (T (finProdFinEquiv.symm i).2) (M.ρ g * T c * (M.ρ g)ᴴ) else 0) *
          (if (finProdFinEquiv.symm j).1 = μ then frobInner (T (finProdFinEquiv.symm j).2) (M.ρ g * T c * (M.ρ g)ᴴ) else 0)) =
        if (finProdFinEquiv.symm i).1 = μ ∧ (finProdFinEquiv.symm j).1 = μ then
          if (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2 then 1 else 0
        else 0 := by
      intro μ
      by_cases h1 : (finProdFinEquiv.symm i).1 = μ <;> by_cases h2 : (finProdFinEquiv.symm j).1 = μ
      · simp_rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (And.intro h1 h2)]
        have hrew : ∀ c : Fin M.dim,
            frobInner (T (finProdFinEquiv.symm i).2) (M.ρ g * T c * (M.ρ g)ᴴ) *
            frobInner (T (finProdFinEquiv.symm j).2) (M.ρ g * T c * (M.ρ g)ᴴ) =
            frobInner (T c) ((M.ρ g)ᴴ * T (finProdFinEquiv.symm i).2 * M.ρ g) *
            frobInner (T c) ((M.ρ g)ᴴ * T (finProdFinEquiv.symm j).2 * M.ρ g) := fun c => by
          rw [frobInner_adj_rho, frobInner_adj_rho, hinner_comm _ (T c), hinner_comm _ (T c)]
        simp_rw [hrew]
        rw [hparseval _ _ (hconj_inv_span _)]
        have hU2 : M.ρ g * (M.ρ g)ᴴ = 1 := by
          have hmem : M.ρ g ∈ Matrix.unitaryGroup (Fin M.repDim) ℂ :=
            Matrix.mem_unitaryGroup_iff'.mpr (M.ρ_unitary g)
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hmem
        have hback : frobInner ((M.ρ g)ᴴ * T (finProdFinEquiv.symm i).2 * M.ρ g)
            ((M.ρ g)ᴴ * T (finProdFinEquiv.symm j).2 * M.ρ g) =
            frobInner (T (finProdFinEquiv.symm i).2) (T (finProdFinEquiv.symm j).2) := by
          have h1' := frobInner_conj_rho M g
            ((M.ρ g)ᴴ * T (finProdFinEquiv.symm i).2 * M.ρ g)
            ((M.ρ g)ᴴ * T (finProdFinEquiv.symm j).2 * M.ρ g)
          have hc : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
              M.ρ g * ((M.ρ g)ᴴ * X * M.ρ g) * (M.ρ g)ᴴ = X := fun X => by
            calc _ = (M.ρ g * (M.ρ g)ᴴ) * X * (M.ρ g * (M.ρ g)ᴴ) := by simp only [Matrix.mul_assoc]
              _ = X := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
          rw [hc, hc] at h1'; exact h1'.symm
        rw [hback, horth]
      · simp_rw [ite_eq_left h1, ite_eq_right h2, mul_zero, Finset.sum_const_zero]
        rw [ite_eq_right (fun h => h2 h.2)]
      · simp_rw [ite_eq_right h1, zero_mul, Finset.sum_const_zero]
        rw [ite_eq_right (fun h => h1 h.1)]
      · simp_rw [ite_eq_right h1, zero_mul, Finset.sum_const_zero]
        rw [ite_eq_right (fun h => h1 h.1)]
    simp_rw [hrow]
    by_cases hij : i = j
    · subst hij
      simp only [and_self, ↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ]
    · have hpne : finProdFinEquiv.symm i ≠ finProdFinEquiv.symm j := fun h => hij (finProdFinEquiv.symm.injective h)
      rw [ite_eq_right hij]
      by_cases hμ : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
      · have hcne : (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 := fun hc =>
          hpne (Prod.ext hμ hc)
        simp only [ite_eq_right hcne, ite_self, Finset.sum_const_zero]
      · refine Finset.sum_eq_zero fun μ _ => ?_
        rw [ite_eq_right (fun h => hμ (h.1.trans h.2.symm))]

/-- Exact orthogonal conjugation of `cellHessianMat` under constant boundary rotation `leftRotCellData`! -/
public theorem cellHessianMat_leftRotCellData (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R) (g : M.G)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ h : M.G, M.ρ h = NormedSpace.exp ((t : ℂ) • T a))
    (hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Xᴴ = -X → (∀ t : ℝ, ∃ h : M.G, M.ρ h = NormedSpace.exp ((t : ℂ) • X)) →
      X ∈ Submodule.span ℝ (Set.range T)) :
    cellHessianMat M (leftRotCellData C₀ g) T =
      adConjMat M T g * cellHessianMat M C₀ T * (adConjMat M T g)ᵀ := by
  -- Both sides are symmetric matrices; show equality of all quadratic forms `⟨v, M v⟩`!
  have hL_sym : (cellHessianMat M (leftRotCellData C₀ g) T).IsHermitian :=
    cellHessianMat_isHermitian M (leftRotCellData C₀ g) T
  have hR_sym : (adConjMat M T g * cellHessianMat M C₀ T * (adConjMat M T g)ᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hH := cellHessianMat_isHermitian M C₀ T
    have hHT : (cellHessianMat M C₀ T)ᵀ = cellHessianMat M C₀ T := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH
    rw [hHT, Matrix.mul_assoc]
  have hlin_conj : ∀ v : Fin (2 * M.dim) → ℝ,
      let w : Fin (2 * M.dim) → ℝ := (adConjMat M T g)ᵀ.mulVec v
      (M.ρ g)ᴴ * (linCombPair T (v ∘ finProdFinEquiv)).1 * M.ρ g =
        (linCombPair T (w ∘ finProdFinEquiv)).1 ∧
      (M.ρ g)ᴴ * (linCombPair T (v ∘ finProdFinEquiv)).2 * M.ρ g =
        (linCombPair T (w ∘ finProdFinEquiv)).2 := by
    intro v w
    have hT_lie : ∀ a, IsInLieAlg M (T a) := fun a => ⟨hskew a, hexp a⟩
    have hinv_span : ∀ a, (M.ρ g)ᴴ * T a * M.ρ g ∈ Submodule.span ℝ (Set.range T) := fun a => by
      have hU2 : M.ρ g * (M.ρ g)ᴴ = 1 := by
        have hmem : M.ρ g ∈ Matrix.unitaryGroup (Fin M.repDim) ℂ :=
          Matrix.mem_unitaryGroup_iff'.mpr (M.ρ_unitary g)
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hmem
      have hinv : M.ρ g⁻¹ = (M.ρ g)ᴴ := by
        have h1 : M.ρ g⁻¹ * M.ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
        calc M.ρ g⁻¹ = M.ρ g⁻¹ * (M.ρ g * (M.ρ g)ᴴ) := by rw [hU2, Matrix.mul_one]
          _ = (M.ρ g⁻¹ * M.ρ g) * (M.ρ g)ᴴ := by rw [Matrix.mul_assoc]
          _ = (M.ρ g)ᴴ := by rw [h1, Matrix.one_mul]
      have h2 : M.ρ g⁻¹ * T a * (M.ρ g⁻¹)ᴴ = (M.ρ g)ᴴ * T a * M.ρ g := by
        rw [hinv, Matrix.conjTranspose_conjTranspose]
      rw [← h2]
      let h := rho_mul_conj_isInLieAlg M g⁻¹ (hT_lie a)
      exact hspan _ h.1 h.2
    have hcomp : ∀ μ : Fin 2,
        (M.ρ g)ᴴ * (∑ b : Fin M.dim, ((v (finProdFinEquiv (μ, b)) : ℝ) : ℂ) • T b) * M.ρ g =
        ∑ c : Fin M.dim, ((w (finProdFinEquiv (μ, c)) : ℝ) : ℂ) • T c := by
      intro μ
      rw [Matrix.mul_sum, Finset.sum_mul]
      have hterm : ∀ b : Fin M.dim,
          (M.ρ g)ᴴ * (((v (finProdFinEquiv (μ, b)) : ℝ) : ℂ) • T b) * M.ρ g =
          ∑ c : Fin M.dim, (((v (finProdFinEquiv (μ, b)) *
            frobInner (T b) (M.ρ g * T c * (M.ρ g)ᴴ) : ℝ) : ℂ)) • T c := by
        intro b
        rw [Matrix.mul_smul, Matrix.smul_mul]
        conv_lhs => rw [expand_in_span_basis M T horth (hinv_span b)]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hinner_comm : ∀ A B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ, frobInner A B = frobInner B A := by
          intro A B; unfold frobInner
          have h := Matrix.trace_conjTranspose (Aᴴ * B)
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h
          have hre := congrArg Complex.re h
          simpa [Complex.star_def] using hre.symm
        rw [hinner_comm (T c), ← frobInner_adj_rho, smul_smul, ← Complex.ofReal_mul]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      dsimp only [w, Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp only [Matrix.transpose_apply, adConjMat, Matrix.of_apply, Equiv.symm_apply_apply]
      have hμ_sum : ∀ ν : Fin 2,
          (∑ b : Fin M.dim, (if ν = μ then frobInner (T b) (M.ρ g * T c * (M.ρ g)ᴴ) else 0) *
            v (finProdFinEquiv (ν, b))) =
          if ν = μ then ∑ b : Fin M.dim, v (finProdFinEquiv (μ, b)) *
            frobInner (T b) (M.ρ g * T c * (M.ρ g)ᴴ) else 0 := by
        intro ν
        by_cases hν : ν = μ
        · subst hν; simp only [↓reduceIte]
          exact Finset.sum_congr rfl fun b _ => mul_comm _ _
        · simp [hν]
      simp only [hμ_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      push_cast; rfl
    exact ⟨hcomp 0, hcomp 1⟩
  have hquad : ∀ v : Fin (2 * M.dim) → ℝ,
      dotProduct v ((cellHessianMat M (leftRotCellData C₀ g) T).mulVec v) =
      dotProduct v ((adConjMat M T g * cellHessianMat M C₀ T * (adConjMat M T g)ᵀ).mulVec v) := by
    intro v
    rw [cellHessianMat_quad_eq, pinnedCellHessian_leftRotCellData,
      (hlin_conj v).1, (hlin_conj v).2, ← cellHessianMat_quad_eq]
    have htr : ∀ (A : Matrix (Fin (2 * M.dim)) (Fin (2 * M.dim)) ℝ) (a b : Fin (2 * M.dim) → ℝ),
        dotProduct a (A.mulVec b) = dotProduct (Aᵀ.mulVec a) b := by
      intro A a b
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, htr (adConjMat M T g) v, ← Matrix.mulVec_mulVec]
  -- Deduce entrywise equality of two symmetric matrices from equality of quadratic forms!
  ext i j
  let ei : Fin (2 * M.dim) → ℝ := fun k => if k = i then 1 else 0
  let ej : Fin (2 * M.dim) → ℝ := fun k => if k = j then 1 else 0
  have hpol : ∀ A : Matrix (Fin (2 * M.dim)) (Fin (2 * M.dim)) ℝ, A.IsHermitian →
      dotProduct (ei + ej) (A.mulVec (ei + ej)) - dotProduct ei (A.mulVec ei) - dotProduct ej (A.mulVec ej) =
      2 * A i j := by
    intro A hA
    have hAsym : A j i = A i j := by
      have h1 := congrFun (congrFun hA.eq i) j
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h1
    have h1 : ∀ a b : Fin (2 * M.dim),
        dotProduct (fun k => if k = a then (1 : ℝ) else 0)
          (A.mulVec (fun k => if k = b then (1 : ℝ) else 0)) = A a b := by
      intro a b
      simp [dotProduct, Matrix.mulVec]
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      h1 i i, h1 i j, h1 j i, h1 j j, hAsym]
    ring
  have hL := hpol _ hL_sym
  have hR := hpol _ hR_sym
  have h1 := hquad (ei + ej)
  have h2 := hquad ei
  have h3 := hquad ej
  linarith

open scoped Matrix.Norms.Operator in
/-- Exact `t = 0` derivative of `t ↦ adConjMat M T (expGroupElem M U hU t) i j`: equals `adMatrix M T U i j`! -/
public theorem hasDerivAt_adConjMat_exp (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (U : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hU : IsInLieAlg M U)
    (i j : Fin (2 * M.dim)) :
    HasDerivAt (fun t : ℝ => adConjMat M T (expGroupElem M U hU t) i j)
      (adMatrix M T U i j) 0 := by
  unfold adConjMat adMatrix
  simp only [Matrix.of_apply]
  by_cases hμ : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
  · simp only [hμ, ↓reduceIte]
    have hexp_d : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
        HasDerivAt (fun t : ℝ => NormedSpace.exp ((t : ℂ) • X)) X 0 := fun X => by
      have hd := hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
      simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hd
      have hfun : (fun t : ℝ => NormedSpace.exp (t • X)) =
          (fun t : ℝ => NormedSpace.exp ((t : ℂ) • X)) := funext fun t => by congr 1
      rwa [← hfun]
    have h1 := (hexp_d U).mul_const (T (finProdFinEquiv.symm j).2)
    have h2 := hexp_d (-U)
    have hprod := h1.mul h2
    simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, one_mul, mul_one,
      Matrix.mul_neg] at hprod
    have hmat : HasDerivAt
        (fun t : ℝ => (T (finProdFinEquiv.symm i).2)ᴴ *
          ((NormedSpace.exp ((t : ℂ) • U) * T (finProdFinEquiv.symm j).2) *
            NormedSpace.exp ((t : ℂ) • (-U))))
        ((T (finProdFinEquiv.symm i).2)ᴴ * matAd U (T (finProdFinEquiv.symm j).2)) 0 := by
      have h := hprod.const_mul (T (finProdFinEquiv.symm i).2)ᴴ
      have hsub : U * T (finProdFinEquiv.symm j).2 + -(T (finProdFinEquiv.symm j).2 * U) =
          matAd U (T (finProdFinEquiv.symm j).2) := by
        unfold matAd; rw [sub_eq_add_neg]
      rwa [hsub] at h
    let L : Matrix (Fin M.repDim) (Fin M.repDim) ℂ →L[ℝ] ℝ :=
      Complex.reCLM.comp ((Matrix.traceLinearMap (Fin M.repDim) ℂ ℂ).restrictScalars ℝ).toContinuousLinearMap
    have htr := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hmat
    refine htr.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [Function.comp_apply, frobInner, L]
    rw [rho_expGroupElem]
    have hconj : (NormedSpace.exp ((t : ℂ) • U))ᴴ = NormedSpace.exp ((t : ℂ) • (-U)) := by
      have harg : ((t : ℂ) • U)ᴴ = (t : ℂ) • (-U) := by
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hU.1]
      rw [← harg]
      exact (Matrix.exp_conjTranspose _).symm
    rw [hconj]; rfl
  · simp only [hμ, ↓reduceIte]; exact hasDerivAt_const (0 : ℝ) (0 : ℝ)

/-- Interior subcell predicate (`1 ≤ c₁ ∧ c₁ + 1 < L ∧ 1 ≤ c₂ ∧ c₂ + 1 < L`): every boundary site
of subcell `c` lies strictly inside `ringSites R L` (disjoint from the outer `cellBoundary (R * L)`). -/
def interiorSubcell (L : ℕ) (c : Fin L × Fin L) : Prop :=
  1 ≤ c.1.1 ∧ c.1.1 + 1 < L ∧ 1 ≤ c.2.1 ∧ c.2.1 + 1 < L

/-- On any interior subcell `c`, rotating all ring sites by a constant `U₀` produces the EXACT
same `pinnedCellHessian` as `leftRotCellData (restrictSubcell C ω_ring c) (expGroupElem M U₀ hU₀ t)`! -/
public theorem pinnedCellHessian_restrictSubcell_constRot_interior
    (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (hR : 1 ≤ R) (C : PinnedCellData M β (R * L))
    (c : Fin L × Fin L) (hc : interiorSubcell L c)
    (U₀ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hU₀ : IsInLieAlg M U₀)
    (t : ℝ) (ω_ring : {x // x ∈ ringSites R L} → M.G)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    pinnedCellHessian M (restrictSubcell C (ringRotFlow M (fun _ => U₀) (fun _ => hU₀) t ω_ring) c) A₁ A₂ =
      pinnedCellHessian M (leftRotCellData (restrictSubcell C ω_ring c) (expGroupElem M U₀ hU₀ t)) A₁ A₂ := by
  have hmem_ring : ∀ q : LatticeSite, q ∈ cellBoundary R → subcellShiftSite R c q ∈ ringSites R L := by
    intro q hq
    rcases hc with ⟨hc1, hc1', hc2, hc2'⟩
    unfold cellBoundary cellSites at hq
    rcases Finset.mem_filter.mp hq with ⟨hq_site, hq_bd⟩
    rcases Finset.mem_product.mp hq_site with ⟨hq1, hq2⟩
    rcases Finset.mem_Icc.mp hq1 with ⟨hq1_lo, hq1_hi⟩
    rcases Finset.mem_Icc.mp hq2 with ⟨hq2_lo, hq2_hi⟩
    unfold ringSites
    refine Finset.mem_sdiff.mpr ⟨(mem_cellInterior_iff (R * L) _).mpr ?_, ?_⟩
    · unfold subcellShiftSite; dsimp only; push_cast
      exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    · intro hbi
      rcases Finset.mem_biUnion.mp hbi with ⟨d, _, hd⟩
      unfold subcellInterior at hd
      rcases Finset.mem_map.mp hd with ⟨r, hr, hreq⟩
      have hr_int := (mem_cellInterior_iff R r).mp hr
      have h1 : r.1 + ((d.1.1 * R : ℕ) : ℤ) = q.1 + ((c.1.1 * R : ℕ) : ℤ) :=
        congrArg Prod.fst hreq
      have h2 : r.2 + ((d.2.1 * R : ℕ) : ℤ) = q.2 + ((c.2.1 * R : ℕ) : ℤ) :=
        congrArg Prod.snd hreq
      push_cast at h1 h2
      have hdiv : ∀ (a b : ℤ) (m n : ℕ), 0 < a → a < (R : ℤ) →
          a + (m : ℤ) * (R : ℤ) = b + (n : ℤ) * (R : ℤ) → b ≠ 0 ∧ b ≠ (R : ℤ) := by
        intro a b m n ha1 ha2 heq
        constructor
        · intro hb0; subst hb0
          have hd : ((n : ℤ) - (m : ℤ)) * (R : ℤ) = a := by linarith
          rcases lt_trichotomy (n : ℤ) (m : ℤ) with hlt | heq' | hgt
          · have : (n : ℤ) - (m : ℤ) ≤ -1 := by omega
            nlinarith
          · rw [heq', sub_self, zero_mul] at hd; omega
          · have : 1 ≤ (n : ℤ) - (m : ℤ) := by omega
            nlinarith
        · intro hbR; subst hbR
          have hd : ((n : ℤ) + 1 - (m : ℤ)) * (R : ℤ) = a := by linarith
          rcases lt_trichotomy ((n : ℤ) + 1) (m : ℤ) with hlt | heq' | hgt
          · have : (n : ℤ) + 1 - (m : ℤ) ≤ -1 := by omega
            nlinarith
          · rw [heq', sub_self, zero_mul] at hd; omega
          · have : 1 ≤ (n : ℤ) + 1 - (m : ℤ) := by omega
            nlinarith
      have hq1_ne := hdiv r.1 q.1 d.1.1 c.1.1 hr_int.1 hr_int.2.1 h1
      have hq2_ne := hdiv r.2 q.2 d.2.1 c.2.1 hr_int.2.2.1 hr_int.2.2.2 h2
      rcases hq_bd with h | h | h | h
      · exact hq1_ne.1 h
      · exact hq1_ne.2 h
      · exact hq2_ne.1 h
      · exact hq2_ne.2 h
  set C₁ := restrictSubcell C (ringRotFlow M (fun _ => U₀) (fun _ => hU₀) t ω_ring) c
  set C₂ := leftRotCellData (restrictSubcell C ω_ring c) (expGroupElem M U₀ hU₀ t)
  have hext_eq : ∀ (η : {q // q ∈ cellInterior R} → M.G) (q : LatticeSite), q ∈ cellSites R →
      C₁.extendConfig η q = C₂.extendConfig η q := by
    intro η q hq
    unfold PinnedCellData.extendConfig
    by_cases hin : q ∈ cellInterior R
    · simp only [hin, ↓reduceDIte]
    · simp only [hin, ↓reduceDIte]
      have hbd : q ∈ cellBoundary R := by
        unfold cellInterior at hin
        by_contra hnot
        exact hin (Finset.mem_sdiff.mpr ⟨hq, hnot⟩)
      have hring := hmem_ring q hbd
      dsimp only [C₁, C₂]
      unfold restrictSubcell leftRotCellData ringRotFlow ringExtendConfig
      simp only [hring, ↓reduceDIte]
  have hH_sites : ∀ p ∈ cellHorizEdges R, p ∈ cellSites R ∧ (p.1 + 1, p.2) ∈ cellSites R := fun p hp => by
    unfold cellHorizEdges at hp; unfold cellSites
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    rcases Finset.mem_Ico.mp h1 with ⟨a, b⟩
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨a, by omega⟩, h2⟩,
           Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h2⟩⟩
  have hV_sites : ∀ p ∈ cellVertEdges R, p ∈ cellSites R ∧ (p.1, p.2 + 1) ∈ cellSites R := fun p hp => by
    unfold cellVertEdges at hp; unfold cellSites
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    rcases Finset.mem_Ico.mp h2 with ⟨a, b⟩
    exact ⟨Finset.mem_product.mpr ⟨h1, Finset.mem_Icc.mpr ⟨a, by omega⟩⟩,
           Finset.mem_product.mpr ⟨h1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
  have hB : ∀ η, pinnedCellBoltzmann M C₁ η = pinnedCellBoltzmann M C₂ η := fun η => by
    unfold pinnedCellBoltzmann
    apply congrArg Real.exp; apply congrArg₂ (· + ·)
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [hext_eq η p (hH_sites p hp).1, hext_eq η (p.1 + 1, p.2) (hH_sites p hp).2]; rfl
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [hext_eq η p (hV_sites p hp).1, hext_eq η (p.1, p.2 + 1) (hV_sites p hp).2]; rfl
  have hX : ∀ η, pinnedCellCurrent M C₁ A₁ A₂ (C₁.extendConfig η) =
      pinnedCellCurrent M C₂ A₁ A₂ (C₂.extendConfig η) := fun η => by
    unfold pinnedCellCurrent
    congr 1; apply congrArg₂ (· + ·)
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [hext_eq η p (hH_sites p hp).1, hext_eq η (p.1 + 1, p.2) (hH_sites p hp).2]; rfl
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [hext_eq η p (hV_sites p hp).1, hext_eq η (p.1, p.2 + 1) (hV_sites p hp).2]; rfl
  have hK : ∀ η, pinnedCellContact M C₁ A₁ A₂ (C₁.extendConfig η) =
      pinnedCellContact M C₂ A₁ A₂ (C₂.extendConfig η) := fun η => by
    unfold pinnedCellContact
    congr 1; apply congrArg₂ (· + ·)
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [hext_eq η p (hH_sites p hp).1, hext_eq η (p.1 + 1, p.2) (hH_sites p hp).2]; rfl
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [hext_eq η p (hV_sites p hp).1, hext_eq η (p.1, p.2 + 1) (hV_sites p hp).2]; rfl
  have hZ : pinnedCellZ M C₁ = pinnedCellZ M C₂ := by
    unfold pinnedCellZ; exact integral_congr_ae (Filter.Eventually.of_forall hB)
  have hEX : pinnedCellExpect M C₁ (pinnedCellCurrent M C₁ A₁ A₂) =
      pinnedCellExpect M C₂ (pinnedCellCurrent M C₂ A₁ A₂) := by
    unfold pinnedCellExpect; rw [hZ]
    exact congrArg (fun x => (pinnedCellZ M C₂)⁻¹ * x)
      (integral_congr_ae (Filter.Eventually.of_forall fun η => by dsimp only; rw [hB η, hX η]))
  have hEK : pinnedCellExpect M C₁ (pinnedCellContact M C₁ A₁ A₂) =
      pinnedCellExpect M C₂ (pinnedCellContact M C₂ A₁ A₂) := by
    unfold pinnedCellExpect; rw [hZ]
    exact congrArg (fun x => (pinnedCellZ M C₂)⁻¹ * x)
      (integral_congr_ae (Filter.Eventually.of_forall fun η => by dsimp only; rw [hB η, hK η]))
  have hEV : pinnedCellExpect M C₁
        (fun ω => (pinnedCellCurrent M C₁ A₁ A₂ ω -
          pinnedCellExpect M C₁ (pinnedCellCurrent M C₁ A₁ A₂)) ^ 2) =
      pinnedCellExpect M C₂
        (fun ω => (pinnedCellCurrent M C₂ A₁ A₂ ω -
          pinnedCellExpect M C₂ (pinnedCellCurrent M C₂ A₁ A₂)) ^ 2) := by
    rw [hEX]
    set m0 := pinnedCellExpect M C₂ (pinnedCellCurrent M C₂ A₁ A₂)
    unfold pinnedCellExpect; rw [hZ]
    exact congrArg (fun x => (pinnedCellZ M C₂)⁻¹ * x)
      (integral_congr_ae (Filter.Eventually.of_forall fun η => by dsimp only; rw [hB η, hX η]))
  change pinnedCellHessian M C₁ A₁ A₂ = pinnedCellHessian M C₂ A₁ A₂
  unfold pinnedCellHessian; dsimp only; rw [hEK, hEV]

/-- **Exact interior-subcell constant-rotation commutator identity (`v1.tex:401`):**
on every interior subcell `c`, `∂_{U₀} H_c = [adMatrix M T U₀, H_c]`! -/
public theorem subcellHessianDeriv_constRot_eq_comm
    (M : PCMGroupRep) {β : ℝ} {R L : ℕ} (hR : 1 ≤ R)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ h : M.G, M.ρ h = NormedSpace.exp ((t : ℂ) • T a))
    (hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Xᴴ = -X → (∀ t : ℝ, ∃ h : M.G, M.ρ h = NormedSpace.exp ((t : ℂ) • X)) →
      X ∈ Submodule.span ℝ (Set.range T))
    (c : Fin L × Fin L) (hc : interiorSubcell L c)
    (U₀ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hU₀ : IsInLieAlg M U₀)
    (ω_ring : {x // x ∈ ringSites R L} → M.G) :
    subcellHessianDeriv M C T (fun _ => U₀) (fun _ => hU₀) ω_ring c =
      adMatrix M T U₀ * cellHessianMat M (restrictSubcell C ω_ring c) T -
      cellHessianMat M (restrictSubcell C ω_ring c) T * adMatrix M T U₀ := by
  let H₀ := cellHessianMat M (restrictSubcell C ω_ring c) T
  let O : ℝ → Matrix (Fin (2 * M.dim)) (Fin (2 * M.dim)) ℝ :=
    fun t => adConjMat M T (expGroupElem M U₀ hU₀ t)
  have hO0 : O 0 = 1 := by
    ext i j
    simp only [O, expGroupElem_zero, adConjMat, Matrix.of_apply, map_one, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_apply]
    by_cases hμ : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
    · rw [ite_eq_left hμ, horth]
      by_cases hij : i = j
      · subst hij; simp
      · have hcne : (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 := fun h =>
          hij (finProdFinEquiv.symm.injective (Prod.ext hμ h))
        rw [ite_eq_right hcne, ite_eq_right hij]
    · have hij : i ≠ j := fun h => hμ (by rw [h])
      rw [ite_eq_right hμ, ite_eq_right hij]
  have hH_conj : ∀ t : ℝ,
      cellHessianMat M (restrictSubcell C (ringRotFlow M (fun _ => U₀) (fun _ => hU₀) t ω_ring) c) T =
      O t * H₀ * (O t)ᵀ := by
    intro t
    have hmat : cellHessianMat M (restrictSubcell C (ringRotFlow M (fun _ => U₀) (fun _ => hU₀) t ω_ring) c) T =
        cellHessianMat M (leftRotCellData (restrictSubcell C ω_ring c) (expGroupElem M U₀ hU₀ t)) T := by
      ext i j; unfold cellHessianMat pinnedCellHessianBilin; simp only [Matrix.of_apply]
      rw [pinnedCellHessian_restrictSubcell_constRot_interior M hR C c hc U₀ hU₀ t ω_ring,
          pinnedCellHessian_restrictSubcell_constRot_interior M hR C c hc U₀ hU₀ t ω_ring]
    rw [hmat]
    exact cellHessianMat_leftRotCellData M (restrictSubcell C ω_ring c)
      (expGroupElem M U₀ hU₀ t) T hskew horth hexp hspan
  ext i j
  unfold subcellHessianDeriv ringDeriv
  simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.mul_apply]
  have hfun : (fun t : ℝ => cellHessianMat M
        (restrictSubcell C (ringRotFlow M (fun _ => U₀) (fun _ => hU₀) t ω_ring) c) T i j) =
      fun t : ℝ => ∑ k : Fin (2 * M.dim), ∑ l : Fin (2 * M.dim), O t i k * (H₀ k l * O t j l) := by
    funext t
    rw [hH_conj t]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hfun]
  have hd : HasDerivAt
      (fun t : ℝ => ∑ k : Fin (2 * M.dim), ∑ l : Fin (2 * M.dim), O t i k * (H₀ k l * O t j l))
      (∑ k : Fin (2 * M.dim), ∑ l : Fin (2 * M.dim),
        (adMatrix M T U₀ i k * (H₀ k l * O 0 j l) + O 0 i k * (H₀ k l * adMatrix M T U₀ j l))) 0 := by
    refine HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun l _ => ?_
    have h1 := hasDerivAt_adConjMat_exp M T U₀ hU₀ i k
    have h2 := (hasDerivAt_adConjMat_exp M T U₀ hU₀ j l).const_mul (H₀ k l)
    exact h1.fun_mul h2
  rw [hd.deriv]
  have hO0_ent : ∀ a b, O 0 a b = if a = b then 1 else 0 := fun a b => by
    rw [hO0]; exact Matrix.one_apply
  have hAskew : ∀ a b, adMatrix M T U₀ b a = -adMatrix M T U₀ a b := fun a b =>
    adMatrix_skew M T hskew U₀ hU₀.1 b a
  have hsum1 : (∑ k : Fin (2 * M.dim), ∑ l : Fin (2 * M.dim),
      (adMatrix M T U₀ i k * (H₀ k l * O 0 j l) + O 0 i k * (H₀ k l * adMatrix M T U₀ j l))) =
      (∑ k : Fin (2 * M.dim), adMatrix M T U₀ i k * H₀ k j) +
      (∑ l : Fin (2 * M.dim), H₀ i l * adMatrix M T U₀ j l) := by
    simp_rw [Finset.sum_add_distrib, hO0_ent]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => by simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => by
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hsum1]
  have hneg : (∑ l : Fin (2 * M.dim), H₀ i l * adMatrix M T U₀ j l) =
      -(∑ l : Fin (2 * M.dim), H₀ i l * adMatrix M T U₀ l j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => by rw [hAskew l j]; ring
  rw [hneg]; ring

/-- Linearity of `ringDeriv` with respect to subtraction of Lie potentials `u - v` on `RingSmooth`! -/
public lemma ringDeriv_sub (M : PCMGroupRep) {R L : ℕ}
    (u v : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x)) (hv : ∀ x, IsInLieAlg M (v x))
    (huv : ∀ x, IsInLieAlg M (u x - v x))
    {f : ({x // x ∈ ringSites R L} → M.G) → ℝ} (hf : RingSmooth M R L f)
    (ω_ring : {x // x ∈ ringSites R L} → M.G) :
    ringDeriv M (fun x => u x - v x) huv f ω_ring =
      ringDeriv M u hu f ω_ring - ringDeriv M v hv f ω_ring := by
  rcases hf with ⟨F, hFeq, hFsmooth⟩
  have hfd : ∀ (w : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hw : ∀ x, IsInLieAlg M (w x)),
      ringDeriv M w hw f ω_ring =
        fderiv ℝ F (ringRho M R L ω_ring) (ringRotVecField M R L w (ringRho M R L ω_ring)) := by
    intro w hw
    have hFdiff : HasFDerivAt F (fderiv ℝ F (ringRho M R L ω_ring))
        (ringRho M R L (ringRotFlow M w hw 0 ω_ring)) := by
      rw [ringRotFlow_zero]
      exact ((hFsmooth ω_ring).differentiableAt (by simp)).hasFDerivAt
    have hrho := hasDerivAt_ringRho_ringRot M w hw ω_ring
    have hcomp := hFdiff.comp_hasDerivAt (0 : ℝ) hrho
    have hfun : (fun t => f (ringRotFlow M w hw t ω_ring)) =
        fun t => F (ringRho M R L (ringRotFlow M w hw t ω_ring)) := funext fun t => hFeq _
    unfold ringDeriv; rw [hfun]; exact hcomp.deriv
  rw [hfd _ huv, hfd _ hu, hfd _ hv]
  have hvec : ringRotVecField M R L (fun x => u x - v x) (ringRho M R L ω_ring) =
      ringRotVecField M R L u (ringRho M R L ω_ring) -
      ringRotVecField M R L v (ringRho M R L ω_ring) := by
    ext x i j
    simp only [ringRotVecField, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, Pi.sub_apply, Matrix.sub_mul, Matrix.sub_apply]
  rw [hvec, map_sub]

/-- **Exact interior-subcell shifted-potential Frobenius bound for `E_c(u)` (`v1.tex:397–405`):**
on every interior subcell `c`, `E_c(u) = ∂_u C_c - [A_c, C_c]` satisfies
`4 * ‖E_c(u)‖_HS² ≤ ‖∂_{u - u_anc c} H_c‖_HS²`! -/
public theorem subcellSqrtResidual_interior_frob_le
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L : ℕ} (hR : 1 ≤ R)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
      X ∈ Submodule.span ℝ (Set.range T))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    (c : Fin L × Fin L) (hc : interiorSubcell L c)
    (U₀ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hU₀ : IsInLieAlg M U₀)
    (hdiff : ∀ x, IsInLieAlg M (u x - U₀))
    (ω_ring : {x // x ∈ ringSites R L} → M.G) :
    let Cc := subcellSqrtMat M C h T ω_ring c
    let Ac := adMatrix M T U₀
    let dC := subcellSqrtDeriv M C h T u hu ω_ring c
    4 * realFrobNormSq (dC - (Ac * Cc - Cc * Ac)) ≤
      realFrobNormSq (subcellHessianDeriv M C T (fun x => u x - U₀) hdiff ω_ring c) := by
  have h1 := subcellSqrtResidual_frob_le M hM hβ hh hR C T hskew horth hexp hsup u hu (adMatrix M T U₀) ω_ring c
  have hcomm := subcellHessianDeriv_constRot_eq_comm M hR C T hskew horth hexp hspan c hc U₀ hU₀ ω_ring
  have hsub : subcellHessianDeriv M C T u hu ω_ring c -
      (adMatrix M T U₀ * cellHessianMat M (restrictSubcell C ω_ring c) T -
       cellHessianMat M (restrictSubcell C ω_ring c) T * adMatrix M T U₀) =
      subcellHessianDeriv M C T (fun x => u x - U₀) hdiff ω_ring c := by
    rw [← hcomm]
    ext i j
    simp only [Matrix.sub_apply, subcellHessianDeriv, Matrix.of_apply]
    exact (ringDeriv_sub M u (fun _ => U₀) hu (fun _ => hU₀) hdiff
      (ringSmooth_cellHessianMat M C T c i j) ω_ring).symm
  dsimp only at h1 ⊢
  rwa [hsub] at h1

/-! ### 2. Subcell Disintegration of `ringFieldCurrent` & Concrete `eq:warduse` (`v1.tex:259–283`) -/

/-- Exact subcell-sum decomposition of `pinnedCellCurrentOfField` on `(R * L) × (R * L)`:
`X_{RL}(F)(combineRingSubcells ω_ring η_sub) = L⁻¹ ∑_c X_R(F|_c)(η_sub c)`! -/
public theorem pinnedCellCurrentOfField_subcell_avg
    (M : PCMGroupRep) {β : ℝ} {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (ω_ring : {x // x ∈ ringSites R L} → M.G)
    (η_sub : (c : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G) :
    pinnedCellCurrentOfField M C F₁ F₂ (C.extendConfig (combineRingSubcells R L ω_ring η_sub)) =
      (L : ℝ)⁻¹ * ∑ c : Fin L × Fin L,
        pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))
          ((restrictSubcell C ω_ring c).extendConfig (η_sub c)) := by
  have hR_ne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hH_sites : ∀ q ∈ cellHorizEdges R, q ∈ cellSites R ∧ (q.1 + 1, q.2) ∈ cellSites R := fun q hq => by
    unfold cellHorizEdges at hq; unfold cellSites
    rcases Finset.mem_product.mp hq with ⟨h1, h2⟩
    rcases Finset.mem_Ico.mp h1 with ⟨a, b⟩
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨a, by omega⟩, h2⟩,
           Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h2⟩⟩
  have hV_sites : ∀ q ∈ cellVertEdges R, q ∈ cellSites R ∧ (q.1, q.2 + 1) ∈ cellSites R := fun q hq => by
    unfold cellVertEdges at hq; unfold cellSites
    rcases Finset.mem_product.mp hq with ⟨h1, h2⟩
    rcases Finset.mem_Ico.mp h2 with ⟨a, b⟩
    exact ⟨Finset.mem_product.mpr ⟨h1, Finset.mem_Icc.mpr ⟨a, by omega⟩⟩,
           Finset.mem_product.mpr ⟨h1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
  have hH_sum := cellHorizEdges_subcell_sum hR hL (fun p =>
    C.horizCoupling p * ((M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub) p))ᴴ *
      F₁ p * M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub) (p.1 + 1, p.2))).trace.re)
  have hV_sum := cellVertEdges_subcell_sum hR hL (fun p =>
    C.vertCoupling p * ((M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub) p))ᴴ *
      F₂ p * M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub) (p.1, p.2 + 1))).trace.re)
  have hH_match :
      (∑ c : Fin L × Fin L, ∑ q ∈ cellHorizEdges R,
        horizEdgeWeight R q * (C.horizCoupling (subcellShiftSite R c q) *
          ((M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub) (subcellShiftSite R c q)))ᴴ *
            F₁ (subcellShiftSite R c q) *
            M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub)
              ((subcellShiftSite R c q).1 + 1, (subcellShiftSite R c q).2))).trace.re)) =
      ∑ c : Fin L × Fin L, ∑ q ∈ cellHorizEdges R,
        horizEdgeWeight R q * (restrictSubcell C ω_ring c).horizCoupling q *
          ((M.ρ ((restrictSubcell C ω_ring c).extendConfig (η_sub c) q))ᴴ *
            F₁ (subcellShiftSite R c q) *
            M.ρ ((restrictSubcell C ω_ring c).extendConfig (η_sub c) (q.1 + 1, q.2))).trace.re := by
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun q hq => ?_
    have hsh : ((subcellShiftSite R c q).1 + 1, (subcellShiftSite R c q).2) =
        subcellShiftSite R c (q.1 + 1, q.2) := by
      unfold subcellShiftSite; exact Prod.ext (by dsimp only; omega) rfl
    rw [hsh, extendConfig_combineRingSubcells_subcell C ω_ring η_sub c (hH_sites q hq).1,
        extendConfig_combineRingSubcells_subcell C ω_ring η_sub c (hH_sites q hq).2]
    unfold restrictSubcell; ring
  have hV_match :
      (∑ c : Fin L × Fin L, ∑ q ∈ cellVertEdges R,
        vertEdgeWeight R q * (C.vertCoupling (subcellShiftSite R c q) *
          ((M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub) (subcellShiftSite R c q)))ᴴ *
            F₂ (subcellShiftSite R c q) *
            M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub)
              ((subcellShiftSite R c q).1, (subcellShiftSite R c q).2 + 1))).trace.re)) =
      ∑ c : Fin L × Fin L, ∑ q ∈ cellVertEdges R,
        vertEdgeWeight R q * (restrictSubcell C ω_ring c).vertCoupling q *
          ((M.ρ ((restrictSubcell C ω_ring c).extendConfig (η_sub c) q))ᴴ *
            F₂ (subcellShiftSite R c q) *
            M.ρ ((restrictSubcell C ω_ring c).extendConfig (η_sub c) (q.1, q.2 + 1))).trace.re := by
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun q hq => ?_
    have hsh : ((subcellShiftSite R c q).1, (subcellShiftSite R c q).2 + 1) =
        subcellShiftSite R c (q.1, q.2 + 1) := by
      unfold subcellShiftSite; exact Prod.ext rfl (by dsimp only; omega)
    rw [hsh, extendConfig_combineRingSubcells_subcell C ω_ring η_sub c (hV_sites q hq).1,
        extendConfig_combineRingSubcells_subcell C ω_ring η_sub c (hV_sites q hq).2]
    unfold restrictSubcell; ring
  unfold pinnedCellCurrentOfField
  have hH_rew : (∑ p ∈ cellHorizEdges (R * L),
        horizEdgeWeight (R * L) p * C.horizCoupling p *
          ((M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub) p))ᴴ * F₁ p *
            M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub) (p.1 + 1, p.2))).trace.re) =
      ∑ c : Fin L × Fin L, ∑ q ∈ cellHorizEdges R,
        horizEdgeWeight R q * (restrictSubcell C ω_ring c).horizCoupling q *
          ((M.ρ ((restrictSubcell C ω_ring c).extendConfig (η_sub c) q))ᴴ *
            F₁ (subcellShiftSite R c q) *
            M.ρ ((restrictSubcell C ω_ring c).extendConfig (η_sub c) (q.1 + 1, q.2))).trace.re := by
    calc _ = ∑ p ∈ cellHorizEdges (R * L), horizEdgeWeight (R * L) p * (C.horizCoupling p *
              ((M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub) p))ᴴ * F₁ p *
                M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub) (p.1 + 1, p.2))).trace.re) :=
            Finset.sum_congr rfl fun p _ => mul_assoc _ _ _
      _ = _ := hH_sum.trans hH_match
  have hV_rew : (∑ p ∈ cellVertEdges (R * L),
        vertEdgeWeight (R * L) p * C.vertCoupling p *
          ((M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub) p))ᴴ * F₂ p *
            M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub) (p.1, p.2 + 1))).trace.re) =
      ∑ c : Fin L × Fin L, ∑ q ∈ cellVertEdges R,
        vertEdgeWeight R q * (restrictSubcell C ω_ring c).vertCoupling q *
          ((M.ρ ((restrictSubcell C ω_ring c).extendConfig (η_sub c) q))ᴴ *
            F₂ (subcellShiftSite R c q) *
            M.ρ ((restrictSubcell C ω_ring c).extendConfig (η_sub c) (q.1, q.2 + 1))).trace.re := by
    calc _ = ∑ p ∈ cellVertEdges (R * L), vertEdgeWeight (R * L) p * (C.vertCoupling p *
              ((M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub) p))ᴴ * F₂ p *
                M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub) (p.1, p.2 + 1))).trace.re) :=
            Finset.sum_congr rfl fun p _ => mul_assoc _ _ _
      _ = _ := hV_sum.trans hV_match
  rw [hH_rew, hV_rew, ← Finset.sum_add_distrib, ← Finset.mul_sum]
  push_cast; field_simp [hR_ne, hL_ne]

private lemma continuous_edge_trace_29 {X : Type*} [TopologicalSpace X] (M : PCMGroupRep)
    (F : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (g h : X → M.G)
    (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun x => ((M.ρ (g x))ᴴ * F * M.ρ (h x)).trace.re) := by
  have hrew : (fun x => ((M.ρ (g x))ᴴ * F * M.ρ (h x)).trace.re) =
      fun x => ∑ i : Fin M.repDim, ∑ j : Fin M.repDim, ∑ k : Fin M.repDim,
        (star (M.ρ (g x) j i) * F j k * M.ρ (h x) k i).re := by
    funext x
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul, Complex.re_sum,
      Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
  rw [hrew]
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun k _ => Complex.continuous_re.comp ?_
  have hg' : Continuous (fun x => M.ρ (g x) j i) :=
    (continuous_apply i).comp ((continuous_apply j).comp (M.ρ_continuous.comp hg))
  have hh' : Continuous (fun x => M.ρ (h x) k i) :=
    (continuous_apply i).comp ((continuous_apply k).comp (M.ρ_continuous.comp hh))
  exact ((continuous_star.comp hg').mul continuous_const).mul hh'

/-- Exact tower-property disintegration for `ringFieldCurrent`:
`ringExpect M C (ringFieldCurrent M C F₁ F₂) = pinnedCellExpect M C (pinnedCellCurrentOfField M C F₁ F₂)`! -/
public theorem ringExpect_ringFieldCurrent_eq_pinnedCellExpect
    (M : PCMGroupRep) {β : ℝ} {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    ringExpect M C (ringFieldCurrent M C F₁ F₂) =
      pinnedCellExpect M C (pinnedCellCurrentOfField M C F₁ F₂) := by
  have hcont_ext_full : ∀ p : LatticeSite,
      Continuous (fun q : ({y // y ∈ ringSites R L} → M.G) ×
          ((c : Fin L × Fin L) → {x // x ∈ cellInterior R} → M.G) =>
        C.extendConfig (combineRingSubcells R L q.1 q.2) p) := fun p => by
    unfold PinnedCellData.extendConfig
    by_cases hp : p ∈ cellInterior (R * L)
    · simp only [hp, ↓reduceDIte]
      have hcomb : Continuous (fun q : ({y // y ∈ ringSites R L} → M.G) ×
          ((c : Fin L × Fin L) → {x // x ∈ cellInterior R} → M.G) =>
          combineRingSubcells R L q.1 q.2 ⟨p, hp⟩) := by
        unfold combineRingSubcells
        by_cases h1 : p ∈ ringSites R L
        · simp only [h1, ↓reduceDIte]
          exact (continuous_apply (⟨p, h1⟩ : {y // y ∈ ringSites R L})).comp continuous_fst
        · simp only [h1, ↓reduceDIte]
          exact (continuous_apply _).comp ((continuous_apply _).comp continuous_snd)
      exact hcomb
    · simp only [hp, ↓reduceDIte]; exact continuous_const
  have hcont_B : Continuous (fun q : ({y // y ∈ ringSites R L} → M.G) ×
      ((c : Fin L × Fin L) → {x // x ∈ cellInterior R} → M.G) =>
      pinnedCellBoltzmann M C (combineRingSubcells R L q.1 q.2)) :=
    continuous_pinnedCellBoltzmann_of_ext
      (X := ({y // y ∈ ringSites R L} → M.G) × ((c : Fin L × Fin L) → {x // x ∈ cellInterior R} → M.G))
      M (fun _ => C)
      (fun q => combineRingSubcells R L q.1 q.2)
      (fun e => continuous_const (y := C.horizCoupling e))
      (fun e => continuous_const (y := C.vertCoupling e)) hcont_ext_full
  have hcont_X : Continuous (fun q : ({y // y ∈ ringSites R L} → M.G) ×
      ((c : Fin L × Fin L) → {x // x ∈ cellInterior R} → M.G) =>
      pinnedCellCurrentOfField M C F₁ F₂ (C.extendConfig (combineRingSubcells R L q.1 q.2))) := by
    unfold pinnedCellCurrentOfField
    refine Continuous.mul continuous_const (Continuous.add ?_ ?_)
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact continuous_edge_trace_29 M (F₁ p) _ _ (hcont_ext_full p) (hcont_ext_full (p.1 + 1, p.2))
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact continuous_edge_trace_29 M (F₂ p) _ _ (hcont_ext_full p) (hcont_ext_full (p.1, p.2 + 1))
  symm
  unfold pinnedCellExpect ringExpect
  congr 1
  rw [integral_cellInterior_eq_iterated M R L _ (hcont_B.mul hcont_X)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω_ring => ?_)
  simp_rw [pinnedCellBoltzmann_subcell_factor M hR hL C ω_ring,
    pinnedCellCurrentOfField_subcell_avg M hR hL C F₁ F₂ ω_ring]
  have hinner_rew :
      (fun η_sub : (c : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G =>
        (∏ c : Fin L × Fin L, pinnedCellBoltzmann M (restrictSubcell C ω_ring c) (η_sub c)) *
          ((L : ℝ)⁻¹ * ∑ c : Fin L × Fin L,
            pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
              (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))
              ((restrictSubcell C ω_ring c).extendConfig (η_sub c)))) =
      fun η_sub => (L : ℝ)⁻¹ * ∑ c : Fin L × Fin L,
        (∏ d : Fin L × Fin L, pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d)) *
          pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
            (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))
            ((restrictSubcell C ω_ring c).extendConfig (η_sub c)) := by
    funext η_sub; rw [← mul_assoc, mul_comm _ (L : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
  rw [hinner_rew, integral_const_mul]
  have hW_cont : ∀ c : Fin L × Fin L,
      Continuous (pinnedCellBoltzmann M (restrictSubcell C ω_ring c)) := fun c => by
    refine continuous_pinnedCellBoltzmann_of_ext M (fun _ => restrictSubcell C ω_ring c) id
      (fun e => continuous_const (y := C.horizCoupling (subcellShiftSite R c e)))
      (fun e => continuous_const (y := C.vertCoupling (subcellShiftSite R c e))) fun q => ?_
    unfold PinnedCellData.extendConfig
    by_cases hq : q ∈ cellInterior R
    · simp only [hq, ↓reduceDIte]; exact continuous_apply (⟨q, hq⟩ : {x // x ∈ cellInterior R})
    · simp only [hq, ↓reduceDIte]; exact continuous_const
  have hXc_cont : ∀ c : Fin L × Fin L,
      Continuous (fun η_c : {q // q ∈ cellInterior R} → M.G =>
        pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))
          ((restrictSubcell C ω_ring c).extendConfig η_c)) := fun c => by
    have hext : ∀ q : LatticeSite,
        Continuous (fun η_c : {x // x ∈ cellInterior R} → M.G =>
          (restrictSubcell C ω_ring c).extendConfig η_c q) := fun q => by
      unfold PinnedCellData.extendConfig
      by_cases hq : q ∈ cellInterior R
      · simp only [hq, ↓reduceDIte]; exact continuous_apply (⟨q, hq⟩ : {x // x ∈ cellInterior R})
      · simp only [hq, ↓reduceDIte]; exact continuous_const
    unfold pinnedCellCurrentOfField
    refine Continuous.mul continuous_const (Continuous.add ?_ ?_)
    · refine continuous_finsetSum _ fun q _ => Continuous.mul continuous_const ?_
      exact continuous_edge_trace_29 M (F₁ (subcellShiftSite R c q)) _ _ (hext q) (hext (q.1 + 1, q.2))
    · refine continuous_finsetSum _ fun q _ => Continuous.mul continuous_const ?_
      exact continuous_edge_trace_29 M (F₂ (subcellShiftSite R c q)) _ _ (hext q) (hext (q.1, q.2 + 1))
  rw [integral_finsetSum Finset.univ (f := fun c (η_sub : (d : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G) =>
      (∏ d : Fin L × Fin L, pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d)) *
        pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))
          ((restrictSubcell C ω_ring c).extendConfig (η_sub c)))
    (fun c _ =>
      (((continuous_finsetProd _ fun d _ => (hW_cont d).comp (continuous_apply d)).mul
        ((hXc_cont c).comp (continuous_apply c))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)))]
  have hterm : ∀ c : Fin L × Fin L,
      (∫ η_sub : (d : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G,
        (∏ d : Fin L × Fin L, pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d)) *
          pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
            (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))
            ((restrictSubcell C ω_ring c).extendConfig (η_sub c))
        ∂(subcellProdHaar M R L)) =
      ringWeight M C ω_ring *
        pinnedCellExpect M (restrictSubcell C ω_ring c)
          (pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
            (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))) := by
    intro c
    let g : (Fin L × Fin L) → ({q // q ∈ cellInterior R} → M.G) → ℝ := fun d η_d =>
      if d = c then
        pinnedCellBoltzmann M (restrictSubcell C ω_ring d) η_d *
          pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
            (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))
            ((restrictSubcell C ω_ring c).extendConfig η_d)
      else pinnedCellBoltzmann M (restrictSubcell C ω_ring d) η_d
    have hprod_eq : (fun η_sub : (d : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G =>
        (∏ d : Fin L × Fin L, pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d)) *
          pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
            (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))
            ((restrictSubcell C ω_ring c).extendConfig (η_sub c))) =
        fun η_sub => ∏ d : Fin L × Fin L, g d (η_sub d) := by
      funext η_sub
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c),
          ← Finset.mul_prod_erase Finset.univ (fun d => g d (η_sub d)) (Finset.mem_univ c)]
      dsimp only [g]; simp only [↓reduceIte]
      have hrest : (∏ d ∈ Finset.univ.erase c,
            if d = c then pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d) *
              pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
                (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))
                ((restrictSubcell C ω_ring c).extendConfig (η_sub d))
            else pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d)) =
          ∏ d ∈ Finset.univ.erase c, pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d) :=
        Finset.prod_congr rfl fun d hd => by rw [ite_eq_right (Finset.ne_of_mem_erase hd)]
      rw [hrest]; ring
    rw [hprod_eq]
    unfold subcellProdHaar
    rw [integral_fintype_prod_eq_prod
      (μ := fun _ : Fin L × Fin L => M.productHaar {q // q ∈ cellInterior R}) (f := g),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)]
    dsimp only [g]; simp only [↓reduceIte]
    have hrest_int : (∏ d ∈ Finset.univ.erase c,
          ∫ η_d, (if d = c then
            pinnedCellBoltzmann M (restrictSubcell C ω_ring d) η_d *
              pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
                (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))
                ((restrictSubcell C ω_ring c).extendConfig η_d)
          else pinnedCellBoltzmann M (restrictSubcell C ω_ring d) η_d)
          ∂(M.productHaar {q // q ∈ cellInterior R})) =
        ∏ d ∈ Finset.univ.erase c, pinnedCellZ M (restrictSubcell C ω_ring d) :=
      Finset.prod_congr rfl fun d hd => by simp only [Finset.ne_of_mem_erase hd, ↓reduceIte]; rfl
    rw [hrest_int]
    have hZc_ne : pinnedCellZ M (restrictSubcell C ω_ring c) ≠ 0 := (pinnedCellZ_pos M _).ne'
    have hW_split : ringWeight M C ω_ring =
        pinnedCellZ M (restrictSubcell C ω_ring c) *
          ∏ d ∈ Finset.univ.erase c, pinnedCellZ M (restrictSubcell C ω_ring d) := by
      unfold ringWeight; exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)).symm
    rw [hW_split]; unfold pinnedCellExpect; field_simp [hZc_ne]
  simp_rw [hterm, ← Finset.mul_sum]
  unfold ringFieldCurrent; ring

/-- Direct `[Liu, Prop. 5.1]` (`p = 1`) bound on `|ringExpect M C (ringFieldCurrent M C F₁ F₂)|`
in unit-square `(R * L) × (R * L)` coordinates (`v1.tex:259`), losing ZERO factor of `L`! -/
public theorem abs_ringExpect_ringFieldCurrent_le_of_liu_5_1
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) (hLiu : LiuPinnedCellInputs) :
    ∃ C_1 : ℝ, 0 < C_1 ∧
      ∀ (β : ℝ), 0 < β → ∀ (R L : ℕ), 1 ≤ R → 1 ≤ L →
      ∀ (C : PinnedCellData M β (R * L))
        (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        (∀ e, IsInLieAlg M (F₁ e)) → (∀ e, IsInLieAlg M (F₂ e)) →
        |ringExpect M C (ringFieldCurrent M C F₁ F₂)| ≤
          C_1 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + ((R * L : ℕ) : ℝ)) *
            staggeredCellC1Norm (R * L) F₁ F₂ := by
  obtain ⟨C_1, hC1_pos, h51⟩ := hLiu.liu_prop_5_1 M hM 1 le_rfl
  refine ⟨C_1, hC1_pos, fun β hβ R L hR hL C F₁ F₂ hF₁ hF₂ => ?_⟩
  rw [ringExpect_ringFieldCurrent_eq_pinnedCellExpect M hR hL C F₁ F₂]
  have h1 := h51 β hβ (R * L) (Nat.mul_pos hR hL) C F₁ F₂ hF₁ hF₂
  simp only [pow_one, Nat.cast_one, div_one, Real.rpow_one] at h1
  have hZpos : 0 < pinnedCellZ M C := pinnedCellZ_pos M C
  have htri : |pinnedCellExpect M C (pinnedCellCurrentOfField M C F₁ F₂)| ≤
      pinnedCellExpect M C (fun ω => |pinnedCellCurrentOfField M C F₁ F₂ ω|) := by
    unfold pinnedCellExpect
    rw [abs_mul, abs_inv, abs_of_pos hZpos]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hZpos.le)
    calc |∫ η, pinnedCellBoltzmann M C η * pinnedCellCurrentOfField M C F₁ F₂ (C.extendConfig η)
            ∂(M.productHaar {x // x ∈ cellInterior (R * L)})|
        ≤ ∫ η, |pinnedCellBoltzmann M C η * pinnedCellCurrentOfField M C F₁ F₂ (C.extendConfig η)|
            ∂(M.productHaar {x // x ∈ cellInterior (R * L)}) := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun η => pinnedCellBoltzmann M C η * pinnedCellCurrentOfField M C F₁ F₂ (C.extendConfig η))
      _ = ∫ η, pinnedCellBoltzmann M C η * |pinnedCellCurrentOfField M C F₁ F₂ (C.extendConfig η)|
            ∂(M.productHaar {x // x ∈ cellInterior (R * L)}) :=
          integral_congr_ae (Filter.Eventually.of_forall fun η => by
            dsimp only
            have hbp : 0 < pinnedCellBoltzmann M C η := by unfold pinnedCellBoltzmann; exact Real.exp_pos _
            rw [abs_mul, abs_of_pos hbp])
  exact htri.trans h1

/-- Bilinear subcell Hessian oscillation bound:
`|H_c(F, G) - H_c(F₀, G₀)| ≤ (β + (C_2 (1 + β d) log(2 + R))²) * (N₁(F - F₀) N₁(G) + N₁(F₀) N₁(G - G₀))`! -/
public theorem abs_pinnedCellFieldHessianBilin_sub_le_of_liu_5_1
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) (hLiu : LiuMomentBound) :
    ∃ C_2 : ℝ, 0 < C_2 ∧
      ∀ (β : ℝ), 0 < β → ∀ (R : ℕ), 1 ≤ R →
      ∀ (C₀ : PinnedCellData M β R)
        (F₁ F₂ G₁ G₂ F₀₁ F₀₂ G₀₁ G₀₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        (∀ e, IsInLieAlg M (F₁ e)) → (∀ e, IsInLieAlg M (F₂ e)) →
        (∀ e, IsInLieAlg M (G₁ e)) → (∀ e, IsInLieAlg M (G₂ e)) →
        (∀ e, IsInLieAlg M (F₀₁ e)) → (∀ e, IsInLieAlg M (F₀₂ e)) →
        (∀ e, IsInLieAlg M (G₀₁ e)) → (∀ e, IsInLieAlg M (G₀₂ e)) →
        (∀ e, IsInLieAlg M (F₁ e - F₀₁ e)) → (∀ e, IsInLieAlg M (F₂ e - F₀₂ e)) →
        (∀ e, IsInLieAlg M (G₁ e - G₀₁ e)) → (∀ e, IsInLieAlg M (G₂ e - G₀₂ e)) →
        |pinnedCellFieldHessianBilin M C₀ F₁ F₂ G₁ G₂ -
          pinnedCellFieldHessianBilin M C₀ F₀₁ F₀₂ G₀₁ G₀₂| ≤
          (β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2) *
            (staggeredCellC1Norm R (fun e => F₁ e - F₀₁ e) (fun e => F₂ e - F₀₂ e) *
               staggeredCellC1Norm R G₁ G₂ +
             staggeredCellC1Norm R F₀₁ F₀₂ *
               staggeredCellC1Norm R (fun e => G₁ e - G₀₁ e) (fun e => G₂ e - G₀₂ e)) := by
  obtain ⟨C_2, hC2_pos, hbd⟩ := abs_pinnedCellFieldHessianBilin_le_of_liu_5_1 M hM hLiu
  refine ⟨C_2, hC2_pos, fun β hβ R hR C₀ F₁ F₂ G₁ G₂ F₀₁ F₀₂ G₀₁ G₀₂
      hF₁ hF₂ hG₁ hG₂ hF₀₁ hF₀₂ hG₀₁ hG₀₂ hdF₁ hdF₂ hdG₁ hdG₂ => ?_⟩
  have htr_c : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.trace.re) := by
    have htr : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.trace) := by
      unfold Matrix.trace Matrix.diag
      exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
    exact Complex.continuous_re.comp htr
  have hct_c : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => Aᴴ) :=
    continuous_pi fun i => continuous_pi fun j =>
      continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
  have hext : ∀ p, Continuous (fun η : {x // x ∈ cellInterior R} → M.G => C₀.extendConfig η p) := fun p => by
    unfold PinnedCellData.extendConfig
    by_cases hp : p ∈ cellInterior R
    · simp only [hp, ↓reduceDIte]; exact continuous_apply (⟨p, hp⟩ : {x // x ∈ cellInterior R})
    · simp only [hp, ↓reduceDIte]; exact continuous_const
  have hB_cont : Continuous (pinnedCellBoltzmann M C₀) :=
    continuous_pinnedCellBoltzmann_of_ext M (fun _ => C₀) id
      (fun e => continuous_const (y := C₀.horizCoupling e))
      (fun e => continuous_const (y := C₀.vertCoupling e)) hext
  have hX_cont : ∀ (H₁ H₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      Continuous (fun η => pinnedCellCurrentOfField M C₀ H₁ H₂ (C₀.extendConfig η)) := fun H₁ H₂ => by
    unfold pinnedCellCurrentOfField
    refine Continuous.mul continuous_const (Continuous.add ?_ ?_)
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact htr_c.comp (((hct_c.comp (M.ρ_continuous.comp (hext p))).matrix_mul
        continuous_const).matrix_mul (M.ρ_continuous.comp (hext (p.1 + 1, p.2))))
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact htr_c.comp (((hct_c.comp (M.ρ_continuous.comp (hext p))).matrix_mul
        continuous_const).matrix_mul (M.ρ_continuous.comp (hext (p.1, p.2 + 1))))
  have hK_cont : ∀ (H₁ H₂ J₁ J₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      Continuous (fun η => pinnedCellFieldContactBilin M C₀ H₁ H₂ J₁ J₂ (C₀.extendConfig η)) := fun H₁ H₂ J₁ J₂ => by
    unfold pinnedCellFieldContactBilin
    refine Continuous.mul continuous_const (Continuous.add ?_ ?_)
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact htr_c.comp (((hct_c.comp (M.ρ_continuous.comp (hext p))).matrix_mul
        continuous_const).matrix_mul (M.ρ_continuous.comp (hext (p.1 + 1, p.2))))
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact htr_c.comp (((hct_c.comp (M.ρ_continuous.comp (hext p))).matrix_mul
        continuous_const).matrix_mul (M.ρ_continuous.comp (hext (p.1, p.2 + 1))))
  have hexp_add : ∀ (f g : LatticeConfig M.G → ℝ),
      Continuous (fun η => f (C₀.extendConfig η)) → Continuous (fun η => g (C₀.extendConfig η)) →
      pinnedCellExpect M C₀ (fun ω => f ω + g ω) = pinnedCellExpect M C₀ f + pinnedCellExpect M C₀ g := by
    intro f g hf hg; unfold pinnedCellExpect
    have hIf : Integrable (fun η => pinnedCellBoltzmann M C₀ η * f (C₀.extendConfig η))
        (M.productHaar {x // x ∈ cellInterior R}) :=
      (hB_cont.mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hIg : Integrable (fun η => pinnedCellBoltzmann M C₀ η * g (C₀.extendConfig η))
        (M.productHaar {x // x ∈ cellInterior R}) :=
      (hB_cont.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hrew : (fun η => pinnedCellBoltzmann M C₀ η * (f (C₀.extendConfig η) + g (C₀.extendConfig η))) =
        fun η => pinnedCellBoltzmann M C₀ η * f (C₀.extendConfig η) +
          pinnedCellBoltzmann M C₀ η * g (C₀.extendConfig η) := funext fun η => by ring
    rw [hrew, integral_add hIf hIg, mul_add]
  have hH_add_left : ∀ (A₁ A₂ A₁' A₂' B₁ B₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      pinnedCellFieldHessianBilin M C₀ (fun e => A₁ e + A₁' e) (fun e => A₂ e + A₂' e) B₁ B₂ =
        pinnedCellFieldHessianBilin M C₀ A₁ A₂ B₁ B₂ +
        pinnedCellFieldHessianBilin M C₀ A₁' A₂' B₁ B₂ := by
    intro A₁ A₂ A₁' A₂' B₁ B₂
    unfold pinnedCellFieldHessianBilin
    have hK : pinnedCellExpect M C₀ (pinnedCellFieldContactBilin M C₀ (fun e => A₁ e + A₁' e) (fun e => A₂ e + A₂' e) B₁ B₂) =
        pinnedCellExpect M C₀ (pinnedCellFieldContactBilin M C₀ A₁ A₂ B₁ B₂) +
        pinnedCellExpect M C₀ (pinnedCellFieldContactBilin M C₀ A₁' A₂' B₁ B₂) := by
      rw [← hexp_add _ _ (hK_cont A₁ A₂ B₁ B₂) (hK_cont A₁' A₂' B₁ B₂)]
      congr 1; funext ω; unfold pinnedCellFieldContactBilin
      have htr : ∀ (X X' Y U V : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
          (Uᴴ * ((X + X') * Y + Y * (X + X')) * V).trace.re =
          (Uᴴ * (X * Y + Y * X) * V).trace.re + (Uᴴ * (X' * Y + Y * X') * V).trace.re := fun X X' Y U V => by
        have hm : (X + X') * Y + Y * (X + X') = (X * Y + Y * X) + (X' * Y + Y * X') := by
          rw [Matrix.add_mul, Matrix.mul_add]; abel
        rw [hm, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
      simp_rw [htr, mul_add, Finset.sum_add_distrib]; ring
    have hm : pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ (fun e => A₁ e + A₁' e) (fun e => A₂ e + A₂' e)) =
        pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ A₁ A₂) +
        pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ A₁' A₂') := by
      have hfun : pinnedCellCurrentOfField M C₀ (fun e => A₁ e + A₁' e) (fun e => A₂ e + A₂' e) =
          fun ω => pinnedCellCurrentOfField M C₀ A₁ A₂ ω + pinnedCellCurrentOfField M C₀ A₁' A₂' ω :=
        funext (pinnedCellCurrentOfField_add M C₀ A₁ A₂ A₁' A₂')
      rw [hfun]; exact hexp_add _ _ (hX_cont A₁ A₂) (hX_cont A₁' A₂')
    have hV : pinnedCellExpect M C₀ (fun ω =>
          (pinnedCellCurrentOfField M C₀ (fun e => A₁ e + A₁' e) (fun e => A₂ e + A₂' e) ω -
            pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ (fun e => A₁ e + A₁' e) (fun e => A₂ e + A₂' e))) *
          (pinnedCellCurrentOfField M C₀ B₁ B₂ ω - pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ B₁ B₂))) =
        pinnedCellExpect M C₀ (fun ω =>
          (pinnedCellCurrentOfField M C₀ A₁ A₂ ω - pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ A₁ A₂)) *
          (pinnedCellCurrentOfField M C₀ B₁ B₂ ω - pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ B₁ B₂))) +
        pinnedCellExpect M C₀ (fun ω =>
          (pinnedCellCurrentOfField M C₀ A₁' A₂' ω - pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ A₁' A₂')) *
          (pinnedCellCurrentOfField M C₀ B₁ B₂ ω - pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ B₁ B₂))) := by
      rw [← hexp_add _ _ (((hX_cont A₁ A₂).sub continuous_const).mul ((hX_cont B₁ B₂).sub continuous_const))
        (((hX_cont A₁' A₂').sub continuous_const).mul ((hX_cont B₁ B₂).sub continuous_const))]
      congr 1; funext ω; rw [pinnedCellCurrentOfField_add, hm]; ring
    linarith
  have hH_symm : ∀ (A₁ A₂ B₁ B₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      pinnedCellFieldHessianBilin M C₀ A₁ A₂ B₁ B₂ = pinnedCellFieldHessianBilin M C₀ B₁ B₂ A₁ A₂ := by
    intro A₁ A₂ B₁ B₂; unfold pinnedCellFieldHessianBilin
    congr 1
    · congr 1; funext ω; unfold pinnedCellFieldContactBilin
      simp_rw [add_comm (A₁ _ * B₁ _), add_comm (A₂ _ * B₂ _)]
    · congr 1; funext ω; ring
  have hsplit : pinnedCellFieldHessianBilin M C₀ F₁ F₂ G₁ G₂ -
      pinnedCellFieldHessianBilin M C₀ F₀₁ F₀₂ G₀₁ G₀₂ =
      pinnedCellFieldHessianBilin M C₀ (fun e => F₁ e - F₀₁ e) (fun e => F₂ e - F₀₂ e) G₁ G₂ +
      pinnedCellFieldHessianBilin M C₀ F₀₁ F₀₂ (fun e => G₁ e - G₀₁ e) (fun e => G₂ e - G₀₂ e) := by
    have hF : F₁ = (fun e => (F₁ e - F₀₁ e) + F₀₁ e) ∧ F₂ = (fun e => (F₂ e - F₀₂ e) + F₀₂ e) :=
      ⟨funext fun e => by abel, funext fun e => by abel⟩
    have hG : G₁ = (fun e => (G₁ e - G₀₁ e) + G₀₁ e) ∧ G₂ = (fun e => (G₂ e - G₀₂ e) + G₀₂ e) :=
      ⟨funext fun e => by abel, funext fun e => by abel⟩
    have h1 : pinnedCellFieldHessianBilin M C₀ F₁ F₂ G₁ G₂ =
        pinnedCellFieldHessianBilin M C₀ (fun e => F₁ e - F₀₁ e) (fun e => F₂ e - F₀₂ e) G₁ G₂ +
        pinnedCellFieldHessianBilin M C₀ F₀₁ F₀₂ G₁ G₂ := by
      conv_lhs => rw [hF.1, hF.2]
      exact hH_add_left _ _ _ _ _ _
    have h2 : pinnedCellFieldHessianBilin M C₀ F₀₁ F₀₂ G₁ G₂ =
        pinnedCellFieldHessianBilin M C₀ F₀₁ F₀₂ (fun e => G₁ e - G₀₁ e) (fun e => G₂ e - G₀₂ e) +
        pinnedCellFieldHessianBilin M C₀ F₀₁ F₀₂ G₀₁ G₀₂ := by
      rw [hH_symm F₀₁ F₀₂ G₁ G₂, hH_symm F₀₁ F₀₂ (fun e => G₁ e - G₀₁ e), hH_symm F₀₁ F₀₂ G₀₁ G₀₂]
      conv_lhs => rw [hG.1, hG.2]
      exact hH_add_left _ _ _ _ _ _
    linarith
  rw [hsplit]
  have hb1 := hbd β hβ R hR C₀ (fun e => F₁ e - F₀₁ e) (fun e => F₂ e - F₀₂ e) G₁ G₂ hdF₁ hdF₂ hG₁ hG₂
  have hb2 := hbd β hβ R hR C₀ F₀₁ F₀₂ (fun e => G₁ e - G₀₁ e) (fun e => G₂ e - G₀₂ e) hF₀₁ hF₀₂ hdG₁ hdG₂
  have htri := le_trans (abs_add_le _ _) (add_le_add hb1 hb2)
  linarith

/-- Measurability of `ω_ring ↦ pinnedCellFieldHessianBilin M (restrictSubcell C ω_ring c) A B`. -/
private lemma subcell_fieldHessianBilin_meas (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L)) (c : Fin L × Fin L)
    (A₁ A₂ B₁ B₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    AEStronglyMeasurable (fun ω_ring =>
      pinnedCellFieldHessianBilin M (restrictSubcell C ω_ring c)
        (fun q => A₁ (subcellShiftSite R c q)) (fun q => A₂ (subcellShiftSite R c q))
        (fun q => B₁ (subcellShiftSite R c q)) (fun q => B₂ (subcellShiftSite R c q)))
      (M.productHaar {x // x ∈ ringSites R L}) := by
  let μR := M.productHaar {x // x ∈ ringSites R L}
  let μI := M.productHaar {q // q ∈ cellInterior R}
  have hB_c : Continuous (fun p : ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G) =>
      pinnedCellBoltzmann M (restrictSubcell C p.1 c) p.2) :=
    continuous_pinnedCellBoltzmann_of_ext
      (X := ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G))
      M (fun p => restrictSubcell C p.1 c) Prod.snd
      (fun e => continuous_const (y := C.horizCoupling (subcellShiftSite R c e)))
      (fun e => continuous_const (y := C.vertCoupling (subcellShiftSite R c e)))
      (continuous_extend_subcell_joint M C c)
  have hX_c : ∀ (H₁ H₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      Continuous (fun p : ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G) =>
        pinnedCellCurrentOfField M (restrictSubcell C p.1 c)
          (fun q => H₁ (subcellShiftSite R c q)) (fun q => H₂ (subcellShiftSite R c q))
          ((restrictSubcell C p.1 c).extendConfig p.2)) := fun H₁ H₂ => by
    unfold pinnedCellCurrentOfField
    refine Continuous.mul (continuous_const (y := -((1 : ℝ) / (R : ℝ)))) (Continuous.add ?_ ?_)
    · refine continuous_finsetSum _ fun q _ =>
        Continuous.mul (continuous_const (y := horizEdgeWeight R q * C.horizCoupling (subcellShiftSite R c q))) ?_
      exact continuous_edge_trace_29 M (H₁ (subcellShiftSite R c q)) _ _
        (continuous_extend_subcell_joint M C c q) (continuous_extend_subcell_joint M C c (q.1 + 1, q.2))
    · refine continuous_finsetSum _ fun q _ =>
        Continuous.mul (continuous_const (y := vertEdgeWeight R q * C.vertCoupling (subcellShiftSite R c q))) ?_
      exact continuous_edge_trace_29 M (H₂ (subcellShiftSite R c q)) _ _
        (continuous_extend_subcell_joint M C c q) (continuous_extend_subcell_joint M C c (q.1, q.2 + 1))
  have hK_c : Continuous (fun p : ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G) =>
      pinnedCellFieldContactBilin M (restrictSubcell C p.1 c)
        (fun q => A₁ (subcellShiftSite R c q)) (fun q => A₂ (subcellShiftSite R c q))
        (fun q => B₁ (subcellShiftSite R c q)) (fun q => B₂ (subcellShiftSite R c q))
        ((restrictSubcell C p.1 c).extendConfig p.2)) := by
    unfold pinnedCellFieldContactBilin
    refine Continuous.mul (continuous_const (y := -((1 : ℝ) / (2 * (R : ℝ) ^ 2)))) (Continuous.add ?_ ?_)
    · refine continuous_finsetSum _ fun q _ =>
        Continuous.mul (continuous_const (y := horizEdgeWeight R q * C.horizCoupling (subcellShiftSite R c q))) ?_
      exact continuous_edge_trace_29 M _ _ _
        (continuous_extend_subcell_joint M C c q) (continuous_extend_subcell_joint M C c (q.1 + 1, q.2))
    · refine continuous_finsetSum _ fun q _ =>
        Continuous.mul (continuous_const (y := vertEdgeWeight R q * C.vertCoupling (subcellShiftSite R c q))) ?_
      exact continuous_edge_trace_29 M _ _ _
        (continuous_extend_subcell_joint M C c q) (continuous_extend_subcell_joint M C c (q.1, q.2 + 1))
  have hZ_m := (subcell_Z_bm M C c).1.aemeasurable.inv.aestronglyMeasurable
  have h1 := hZ_m.mul (bounded_measurable_integral_compact_prod μR μI
    (fun ω η => pinnedCellBoltzmann M (restrictSubcell C ω c) η *
      pinnedCellFieldContactBilin M (restrictSubcell C ω c)
        (fun q => A₁ (subcellShiftSite R c q)) (fun q => A₂ (subcellShiftSite R c q))
        (fun q => B₁ (subcellShiftSite R c q)) (fun q => B₂ (subcellShiftSite R c q))
        ((restrictSubcell C ω c).extendConfig η))
    (hB_c.mul hK_c)).1
  have h2 := hZ_m.mul (bounded_measurable_integral_compact_prod μR μI
    (fun ω η => pinnedCellBoltzmann M (restrictSubcell C ω c) η *
      (pinnedCellCurrentOfField M (restrictSubcell C ω c)
          (fun q => A₁ (subcellShiftSite R c q)) (fun q => A₂ (subcellShiftSite R c q))
          ((restrictSubcell C ω c).extendConfig η) *
       pinnedCellCurrentOfField M (restrictSubcell C ω c)
          (fun q => B₁ (subcellShiftSite R c q)) (fun q => B₂ (subcellShiftSite R c q))
          ((restrictSubcell C ω c).extendConfig η)))
    (hB_c.mul ((hX_c A₁ A₂).mul (hX_c B₁ B₂)))).1
  have h3 := hZ_m.mul (bounded_measurable_integral_compact_prod μR μI
    (fun ω η => pinnedCellBoltzmann M (restrictSubcell C ω c) η *
      pinnedCellCurrentOfField M (restrictSubcell C ω c)
        (fun q => A₁ (subcellShiftSite R c q)) (fun q => A₂ (subcellShiftSite R c q))
        ((restrictSubcell C ω c).extendConfig η))
    (hB_c.mul (hX_c A₁ A₂))).1
  have h4 := hZ_m.mul (bounded_measurable_integral_compact_prod μR μI
    (fun ω η => pinnedCellBoltzmann M (restrictSubcell C ω c) η *
      pinnedCellCurrentOfField M (restrictSubcell C ω c)
        (fun q => B₁ (subcellShiftSite R c q)) (fun q => B₂ (subcellShiftSite R c q))
        ((restrictSubcell C ω c).extendConfig η))
    (hB_c.mul (hX_c B₁ B₂))).1
  have hrew : (fun ω_ring =>
      pinnedCellFieldHessianBilin M (restrictSubcell C ω_ring c)
        (fun q => A₁ (subcellShiftSite R c q)) (fun q => A₂ (subcellShiftSite R c q))
        (fun q => B₁ (subcellShiftSite R c q)) (fun q => B₂ (subcellShiftSite R c q))) =
      fun ω_ring =>
        pinnedCellExpect M (restrictSubcell C ω_ring c)
          (pinnedCellFieldContactBilin M (restrictSubcell C ω_ring c)
            (fun q => A₁ (subcellShiftSite R c q)) (fun q => A₂ (subcellShiftSite R c q))
            (fun q => B₁ (subcellShiftSite R c q)) (fun q => B₂ (subcellShiftSite R c q))) -
        (pinnedCellExpect M (restrictSubcell C ω_ring c) (fun ω =>
            pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
              (fun q => A₁ (subcellShiftSite R c q)) (fun q => A₂ (subcellShiftSite R c q)) ω *
            pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
              (fun q => B₁ (subcellShiftSite R c q)) (fun q => B₂ (subcellShiftSite R c q)) ω) -
         pinnedCellExpect M (restrictSubcell C ω_ring c)
            (pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
              (fun q => A₁ (subcellShiftSite R c q)) (fun q => A₂ (subcellShiftSite R c q))) *
         pinnedCellExpect M (restrictSubcell C ω_ring c)
            (pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
              (fun q => B₁ (subcellShiftSite R c q)) (fun q => B₂ (subcellShiftSite R c q)))) := by
    funext ω_ring; unfold pinnedCellFieldHessianBilin; congr 1
    set C₀ := restrictSubcell C ω_ring c
    set XA := pinnedCellCurrentOfField M C₀ (fun q => A₁ (subcellShiftSite R c q)) (fun q => A₂ (subcellShiftSite R c q))
    set XB := pinnedCellCurrentOfField M C₀ (fun q => B₁ (subcellShiftSite R c q)) (fun q => B₂ (subcellShiftSite R c q))
    set mA := pinnedCellExpect M C₀ XA
    set mB := pinnedCellExpect M C₀ XB
    have hslice : ∀ (f : ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G) → ℝ),
        Continuous f → Continuous (fun η => f (ω_ring, η)) :=
      fun _ hf => hf.comp ((continuous_const (y := ω_ring)).prodMk continuous_id)
    have hB0 : Continuous (fun η => pinnedCellBoltzmann M C₀ η) := hslice _ hB_c
    have hXA0 : Continuous (fun η => XA (C₀.extendConfig η)) := hslice _ (hX_c A₁ A₂)
    have hXB0 : Continuous (fun η => XB (C₀.extendConfig η)) := hslice _ (hX_c B₁ B₂)
    have hI1 : Integrable (fun η => pinnedCellBoltzmann M C₀ η * (XA (C₀.extendConfig η) * XB (C₀.extendConfig η))) μI :=
      (hB0.mul (hXA0.mul hXB0)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hI2 : Integrable (fun η => pinnedCellBoltzmann M C₀ η * XB (C₀.extendConfig η)) μI :=
      (hB0.mul hXB0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hI3 : Integrable (fun η => pinnedCellBoltzmann M C₀ η * XA (C₀.extendConfig η)) μI :=
      (hB0.mul hXA0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hI4 : Integrable (pinnedCellBoltzmann M C₀) μI :=
      hB0.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hZc : 0 < pinnedCellZ M C₀ := pinnedCellZ_pos M C₀
    unfold pinnedCellExpect
    have he : (fun η => pinnedCellBoltzmann M C₀ η * ((XA (C₀.extendConfig η) - mA) * (XB (C₀.extendConfig η) - mB))) =
        fun η => ((pinnedCellBoltzmann M C₀ η * (XA (C₀.extendConfig η) * XB (C₀.extendConfig η)) -
          mA * (pinnedCellBoltzmann M C₀ η * XB (C₀.extendConfig η))) -
          mB * (pinnedCellBoltzmann M C₀ η * XA (C₀.extendConfig η))) +
          (mA * mB) * pinnedCellBoltzmann M C₀ η := funext fun η => by ring
    have hI12 : Integrable (fun η => pinnedCellBoltzmann M C₀ η * (XA (C₀.extendConfig η) * XB (C₀.extendConfig η)) -
        mA * (pinnedCellBoltzmann M C₀ η * XB (C₀.extendConfig η))) μI := hI1.sub (hI2.const_mul mA)
    have hI123 : Integrable (fun η => (pinnedCellBoltzmann M C₀ η * (XA (C₀.extendConfig η) * XB (C₀.extendConfig η)) -
        mA * (pinnedCellBoltzmann M C₀ η * XB (C₀.extendConfig η))) -
        mB * (pinnedCellBoltzmann M C₀ η * XA (C₀.extendConfig η))) μI := hI12.sub (hI3.const_mul mB)
    rw [he, integral_add hI123 (hI4.const_mul (mA * mB)),
      integral_sub hI12 (hI3.const_mul mB),
      integral_sub hI1 (hI2.const_mul mA), integral_const_mul, integral_const_mul, integral_const_mul]
    have hmA : ∫ η, pinnedCellBoltzmann M C₀ η * XA (C₀.extendConfig η) ∂μI = pinnedCellZ M C₀ * mA := by
      dsimp only [mA, pinnedCellExpect, μI]; field_simp [hZc.ne']
    have hmB : ∫ η, pinnedCellBoltzmann M C₀ η * XB (C₀.extendConfig η) ∂μI = pinnedCellZ M C₀ * mB := by
      dsimp only [mB, pinnedCellExpect, μI]; field_simp [hZc.ne']
    have hZ0 : ∫ η, pinnedCellBoltzmann M C₀ η ∂μI = pinnedCellZ M C₀ := rfl
    rw [hmA, hmB, hZ0]; field_simp [hZc.ne']; ring
  rw [hrew]; exact h1.sub (h2.sub (h3.mul h4))

/-- **FULL CONCRETE `eq:warduse` BOUND (`v1.tex:264–283`)** directly on `jointCellMeasure M C` from
`ConcreteSmoothPoly29.integral_score_mul_jointCurrentOfField_eq` + `LiuPinnedCellInputs.liu_prop_5_1`! -/
public theorem abs_integral_score_mul_jointCurrentOfField_sub_contact_le
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) (hLiu : LiuPinnedCellInputs) :
    ∃ C_1 C_2 : ℝ, 0 < C_1 ∧ 0 < C_2 ∧
      ∀ (β h : ℝ), 0 < β → 0 ≤ h → ∀ (R L : ℕ), 1 ≤ R → 1 ≤ L →
      ∀ (C : PinnedCellData M β (R * L))
        (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (_hskew : ∀ a, (T a)ᴴ = -T a)
        (_horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
        (_hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
        (_hsup : concretePinnedHessianSup M β R ≤ h)
        (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (_hu : ∀ x, IsInLieAlg M (u x))
        (_hbdry : ∀ x ∈ cellBoundary (R * L), u x = 0)
        (dSu_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
        (G₁ G₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (G_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
        (_hG₁ : ∀ e, IsInLieAlg M (G₁ e)) (_hG₂ : ∀ e, IsInLieAlg M (G₂ e))
        (_hBu₁ : ∀ e, IsInLieAlg M ((endpointAvgBracketField u G₁ G₂).1 e))
        (_hBu₂ : ∀ e, IsInLieAlg M ((endpointAvgBracketField u G₁ G₂).2 e))
        (_hdSu₁ : ∀ e, IsInLieAlg M ((discreteGradField (R * L) u).1 e))
        (_hdSu₂ : ∀ e, IsInLieAlg M ((discreteGradField (R * L) u).2 e))
        (_hdF₁ : ∀ c q, IsInLieAlg M ((discreteGradField (R * L) u).1 (subcellShiftSite R c q) -
          (linCombPair T (dSu_anc c)).1))
        (_hdF₂ : ∀ c q, IsInLieAlg M ((discreteGradField (R * L) u).2 (subcellShiftSite R c q) -
          (linCombPair T (dSu_anc c)).2))
        (_hdG₁ : ∀ c q, IsInLieAlg M (G₁ (subcellShiftSite R c q) - (linCombPair T (G_anc c)).1))
        (_hdG₂ : ∀ c q, IsInLieAlg M (G₂ (subcellShiftSite R c q) - (linCombPair T (G_anc c)).2)),
        |(∫ p, jointCurrentOfField M C h T (discreteGradField (R * L) u).1
              (discreteGradField (R * L) u).2 dSu_anc p *
            jointCurrentOfField M C h T G₁ G₂ G_anc p ∂(jointCellMeasure M C)) -
          (h + 1) * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, ∑ i : Fin 2 × Fin M.dim, dSu_anc c i * G_anc c i)| ≤
          C_1 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + ((R * L : ℕ) : ℝ)) *
            staggeredCellC1Norm (R * L) (endpointAvgBracketField u G₁ G₂).1
              (endpointAvgBracketField u G₁ G₂).2 +
          (β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2) *
            (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
              (staggeredCellC1Norm R
                  (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1)
                  (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2) *
                staggeredCellC1Norm R (fun q => G₁ (subcellShiftSite R c q)) (fun q => G₂ (subcellShiftSite R c q)) +
               staggeredCellC1Norm R (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2) *
                staggeredCellC1Norm R
                  (fun q => G₁ (subcellShiftSite R c q) - (linCombPair T (G_anc c)).1)
                  (fun q => G₂ (subcellShiftSite R c q) - (linCombPair T (G_anc c)).2))) := by
  obtain ⟨C_1, hC1_pos, hbd1⟩ := abs_ringExpect_ringFieldCurrent_le_of_liu_5_1 M hM hLiu
  obtain ⟨C_2, hC2_pos, hbd2⟩ := abs_pinnedCellFieldHessianBilin_sub_le_of_liu_5_1 M hM hLiu.liu_prop_5_1
  refine ⟨C_1, C_2, hC1_pos, hC2_pos, fun β h hβ hh R L hR hL C T hskew horth hexp hsup
      u hu hbdry dSu_anc G₁ G₂ G_anc hG₁ hG₂ hBu₁ hBu₂ hdSu₁ hdSu₂ hdF₁ hdF₂ hdG₁ hdG₂ => ?_⟩
  rw [integral_score_mul_jointCurrentOfField_eq M hM hβ hh hR hL C T hskew horth hexp hsup
    u hu hbdry dSu_anc G₁ G₂ G_anc]
  have hcancel :
      ((h + 1) * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, ∑ i : Fin 2 × Fin M.dim, dSu_anc c i * G_anc c i) +
        ringExpect M C (ringFieldCurrent M C (endpointAvgBracketField u G₁ G₂).1
          (endpointAvgBracketField u G₁ G₂).2) +
        ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          ringExpect M C (fun ω_ring =>
            pinnedCellFieldHessianBilin M (restrictSubcell C ω_ring c)
              (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
              (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
              (fun q => G₁ (subcellShiftSite R c q))
              (fun q => G₂ (subcellShiftSite R c q)) -
            pinnedCellHessianBilin M (restrictSubcell C ω_ring c)
              (linCombPair T (dSu_anc c)).1 (linCombPair T (dSu_anc c)).2
              (linCombPair T (G_anc c)).1 (linCombPair T (G_anc c)).2)) -
      (h + 1) * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, ∑ i : Fin 2 × Fin M.dim, dSu_anc c i * G_anc c i) =
      ringExpect M C (ringFieldCurrent M C (endpointAvgBracketField u G₁ G₂).1
        (endpointAvgBracketField u G₁ G₂).2) +
      ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
        ringExpect M C (fun ω_ring =>
          pinnedCellFieldHessianBilin M (restrictSubcell C ω_ring c)
            (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
            (fun q => G₁ (subcellShiftSite R c q))
            (fun q => G₂ (subcellShiftSite R c q)) -
          pinnedCellHessianBilin M (restrictSubcell C ω_ring c)
            (linCombPair T (dSu_anc c)).1 (linCombPair T (dSu_anc c)).2
            (linCombPair T (G_anc c)).1 (linCombPair T (G_anc c)).2) := by ring
  rw [hcancel]
  refine le_trans (abs_add_le _ _) (add_le_add (hbd1 β hβ R L hR hL C _ _ hBu₁ hBu₂) ?_)
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((L : ℝ) ^ 2)⁻¹)]
  have hcell_bd : ∀ c : Fin L × Fin L,
      |ringExpect M C (fun ω_ring =>
          pinnedCellFieldHessianBilin M (restrictSubcell C ω_ring c)
            (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
            (fun q => G₁ (subcellShiftSite R c q))
            (fun q => G₂ (subcellShiftSite R c q)) -
          pinnedCellHessianBilin M (restrictSubcell C ω_ring c)
            (linCombPair T (dSu_anc c)).1 (linCombPair T (dSu_anc c)).2
            (linCombPair T (G_anc c)).1 (linCombPair T (G_anc c)).2)| ≤
      (β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2) *
        (staggeredCellC1Norm R
            (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1)
            (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2) *
          staggeredCellC1Norm R (fun q => G₁ (subcellShiftSite R c q)) (fun q => G₂ (subcellShiftSite R c q)) +
         staggeredCellC1Norm R (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2) *
          staggeredCellC1Norm R
            (fun q => G₁ (subcellShiftSite R c q) - (linCombPair T (G_anc c)).1)
            (fun q => G₂ (subcellShiftSite R c q) - (linCombPair T (G_anc c)).2)) := by
    intro c
    set B_c := (β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2) *
        (staggeredCellC1Norm R
            (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1)
            (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2) *
          staggeredCellC1Norm R (fun q => G₁ (subcellShiftSite R c q)) (fun q => G₂ (subcellShiftSite R c q)) +
         staggeredCellC1Norm R (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2) *
          staggeredCellC1Norm R
            (fun q => G₁ (subcellShiftSite R c q) - (linCombPair T (G_anc c)).1)
            (fun q => G₂ (subcellShiftSite R c q) - (linCombPair T (G_anc c)).2))
    have hpt : ∀ ω_ring,
        |pinnedCellFieldHessianBilin M (restrictSubcell C ω_ring c)
            (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
            (fun q => G₁ (subcellShiftSite R c q))
            (fun q => G₂ (subcellShiftSite R c q)) -
          pinnedCellHessianBilin M (restrictSubcell C ω_ring c)
            (linCombPair T (dSu_anc c)).1 (linCombPair T (dSu_anc c)).2
            (linCombPair T (G_anc c)).1 (linCombPair T (G_anc c)).2| ≤ B_c := by
      intro ω_ring
      rw [← pinnedCellFieldHessianBilin_const]
      have hL1 := linCombPair_isInLieAlg M T hskew horth hexp (dSu_anc c)
      have hL2 := linCombPair_isInLieAlg M T hskew horth hexp (G_anc c)
      exact hbd2 β hβ R hR (restrictSubcell C ω_ring c) _ _ _ _ _ _ _ _
        (fun q => hdSu₁ _) (fun q => hdSu₂ _) (fun q => hG₁ _) (fun q => hG₂ _)
        (fun _ => hL1.1) (fun _ => hL1.2) (fun _ => hL2.1) (fun _ => hL2.2)
        (hdF₁ c) (hdF₂ c) (hdG₁ c) (hdG₂ c)
    have hZ_pos : 0 < pinnedCellZ M C := pinnedCellZ_pos M C
    have hZ_eq := pinnedCellZ_eq_integral_ringWeight M hR hL C
    have hbm_W := ringWeight_bm M C
    obtain ⟨CW, hCW⟩ := hbm_W.2
    have hB_nn : 0 ≤ B_c := le_trans (abs_nonneg _) (hpt (fun _ => 1))
    unfold ringExpect
    rw [abs_mul, abs_inv, abs_of_pos hZ_pos]
    have hI_bound : Integrable (fun ω_ring => ringWeight M C ω_ring * B_c)
        (M.productHaar {x // x ∈ ringSites R L}) :=
      (Integrable.of_bound hbm_W.1 (max 0 CW)
        (Filter.Eventually.of_forall fun ω => le_trans (hCW ω) (le_max_right _ _))).mul_const B_c
    have hI_f : Integrable (fun ω_ring => ringWeight M C ω_ring *
        (pinnedCellFieldHessianBilin M (restrictSubcell C ω_ring c)
            (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
            (fun q => G₁ (subcellShiftSite R c q))
            (fun q => G₂ (subcellShiftSite R c q)) -
          pinnedCellHessianBilin M (restrictSubcell C ω_ring c)
            (linCombPair T (dSu_anc c)).1 (linCombPair T (dSu_anc c)).2
            (linCombPair T (G_anc c)).1 (linCombPair T (G_anc c)).2))
        (M.productHaar {x // x ∈ ringSites R L}) := by
      have hmeas : AEStronglyMeasurable (fun ω_ring =>
          pinnedCellFieldHessianBilin M (restrictSubcell C ω_ring c)
            (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
            (fun q => G₁ (subcellShiftSite R c q))
            (fun q => G₂ (subcellShiftSite R c q)) -
          pinnedCellHessianBilin M (restrictSubcell C ω_ring c)
            (linCombPair T (dSu_anc c)).1 (linCombPair T (dSu_anc c)).2
            (linCombPair T (G_anc c)).1 (linCombPair T (G_anc c)).2)
          (M.productHaar {x // x ∈ ringSites R L}) := by
        simp_rw [← pinnedCellFieldHessianBilin_const]
        exact (subcell_fieldHessianBilin_meas M C c
            (discreteGradField (R * L) u).1 (discreteGradField (R * L) u).2 G₁ G₂).sub
          (subcell_fieldHessianBilin_meas M C c
            (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2)
            (fun _ => (linCombPair T (G_anc c)).1) (fun _ => (linCombPair T (G_anc c)).2))
      exact Integrable.of_bound (hbm_W.1.mul hmeas) (max 0 CW * B_c)
        (Filter.Eventually.of_forall fun ω => by
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul (le_trans (hCW ω) (le_max_right _ _)) (hpt ω) (abs_nonneg _) (le_max_left _ _))
    have hint_le : |∫ ω_ring, ringWeight M C ω_ring *
          (pinnedCellFieldHessianBilin M (restrictSubcell C ω_ring c)
              (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
              (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
              (fun q => G₁ (subcellShiftSite R c q))
              (fun q => G₂ (subcellShiftSite R c q)) -
            pinnedCellHessianBilin M (restrictSubcell C ω_ring c)
              (linCombPair T (dSu_anc c)).1 (linCombPair T (dSu_anc c)).2
              (linCombPair T (G_anc c)).1 (linCombPair T (G_anc c)).2)
          ∂(M.productHaar {x // x ∈ ringSites R L})| ≤
        pinnedCellZ M C * B_c := by
      calc _ ≤ ∫ ω_ring, |ringWeight M C ω_ring *
                (pinnedCellFieldHessianBilin M (restrictSubcell C ω_ring c)
                    (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
                    (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
                    (fun q => G₁ (subcellShiftSite R c q))
                    (fun q => G₂ (subcellShiftSite R c q)) -
                  pinnedCellHessianBilin M (restrictSubcell C ω_ring c)
                    (linCombPair T (dSu_anc c)).1 (linCombPair T (dSu_anc c)).2
                    (linCombPair T (G_anc c)).1 (linCombPair T (G_anc c)).2)|
                ∂(M.productHaar {x // x ∈ ringSites R L}) := by
              simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (fun ω_ring => ringWeight M C ω_ring *
                  (pinnedCellFieldHessianBilin M (restrictSubcell C ω_ring c)
                      (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
                      (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
                      (fun q => G₁ (subcellShiftSite R c q))
                      (fun q => G₂ (subcellShiftSite R c q)) -
                    pinnedCellHessianBilin M (restrictSubcell C ω_ring c)
                      (linCombPair T (dSu_anc c)).1 (linCombPair T (dSu_anc c)).2
                      (linCombPair T (G_anc c)).1 (linCombPair T (G_anc c)).2))
        _ ≤ ∫ ω_ring, ringWeight M C ω_ring * B_c ∂(M.productHaar {x // x ∈ ringSites R L}) :=
            integral_mono hI_f.abs hI_bound fun ω => by
              dsimp only
              rw [abs_mul, abs_of_pos (ringWeight_pos M C ω)]
              exact mul_le_mul_of_nonneg_left (hpt ω) (ringWeight_pos M C ω).le
        _ = pinnedCellZ M C * B_c := by rw [integral_mul_const, ← hZ_eq]
    calc (pinnedCellZ M C)⁻¹ *
          |∫ ω_ring, ringWeight M C ω_ring * _ ∂(M.productHaar {x // x ∈ ringSites R L})|
        ≤ (pinnedCellZ M C)⁻¹ * (pinnedCellZ M C * B_c) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hZ_pos.le)
      _ = B_c := by field_simp [hZ_pos.ne']
  have hsum_le :
      |∑ c : Fin L × Fin L,
        ringExpect M C (fun ω_ring =>
          pinnedCellFieldHessianBilin M (restrictSubcell C ω_ring c)
            (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
            (fun q => G₁ (subcellShiftSite R c q))
            (fun q => G₂ (subcellShiftSite R c q)) -
          pinnedCellHessianBilin M (restrictSubcell C ω_ring c)
            (linCombPair T (dSu_anc c)).1 (linCombPair T (dSu_anc c)).2
            (linCombPair T (G_anc c)).1 (linCombPair T (G_anc c)).2)| ≤
      (β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2) *
        ∑ c : Fin L × Fin L,
          (staggeredCellC1Norm R
              (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1)
              (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2) *
            staggeredCellC1Norm R (fun q => G₁ (subcellShiftSite R c q)) (fun q => G₂ (subcellShiftSite R c q)) +
           staggeredCellC1Norm R (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2) *
            staggeredCellC1Norm R
              (fun q => G₁ (subcellShiftSite R c q) - (linCombPair T (G_anc c)).1)
              (fun q => G₂ (subcellShiftSite R c q) - (linCombPair T (G_anc c)).2)) := by
    rw [Finset.mul_sum]
    exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c _ => hcell_bd c)
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ ((L : ℝ) ^ 2)⁻¹)
  rw [mul_left_comm] at hmul
  exact hmul

end PCMMassGap
