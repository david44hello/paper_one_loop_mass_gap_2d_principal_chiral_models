-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Proofs.ExpChordAsymptotic
public import PCMMassGap.Proofs.GeneralObsKernel
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Local Exponential Haar Density on Compact Lie Groups (§4)

Proves `exists_local_exp_haar_chart` for EVERY compact Lie group representation `(M : PCMGroupRep)`
with an orthonormal real tangent Lie-algebra basis `T : Fin M.dim → M_{repDim}(ℂ)`:
1. Duhamel's derivative of the matrix exponential `D(exp)_X(Xcoord v) = exp(X) * Xcoord (dexpBasisMat T X 1 *ᵥ v)`.
2. Local exponential homeomorphism `ψ : W₀ ≃ₜ Metric.ball (0 : Fin M.dim → ℝ) r₀` with inverse
   `expMap y` (`M.ρ (expMap y) = exp(∑_a y_a T_a)`), constructed from `cartan_local_exp_chart` and
   the Inverse Function Theorem on `Φ(A) = exp(π_𝔤 A) * exp(π_{𝔤^⊥} A)`.
3. Exact left-translation Jacobian identity `|det D(L_a)(y)| * ρ(L_a y) = ρ(y)` where
   `ρ(y) = det (dexpBasisMat T (Xcoord y) 1) > 0` on `Metric.ball 0 r₀`.
4. Local left-invariance of `ρ(y) dy` via `MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul`,
   bi-invariance + inversion-invariance of `M.haarProb`, and Fubini uniqueness giving
   `Measure.map ψ (M.haarProb.restrict W₀) = (volume.restrict (Metric.ball 0 r₀)).withDensity (ENNReal.ofReal ∘ (c₀ * ρ))`
   with `c₀ > 0`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology ENNReal Matrix.Norms.Operator
open MeasureTheory Filter

/-! ### 1. Topology-Diamond-Free `LMat` (Complex) and `RMat` (Real) Wrappers -/

private def LMatH (N : ℕ) : Type := Matrix (Fin N) (Fin N) ℂ
private def LMatH.mk {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : LMatH N := A
private def LMatH.val {N : ℕ} (a : LMatH N) : Matrix (Fin N) (Fin N) ℂ := a

private noncomputable local instance {N : ℕ} : NormedRing (LMatH N) :=
  Matrix.linftyOpNormedRing (n := Fin N) (α := ℂ)
private noncomputable local instance {N : ℕ} : NormedAlgebra ℂ (LMatH N) :=
  Matrix.linftyOpNormedAlgebra (n := Fin N) (R := ℂ) (α := ℂ)
private noncomputable local instance {N : ℕ} : NormedAlgebra ℝ (LMatH N) :=
  Matrix.linftyOpNormedAlgebra (n := Fin N) (R := ℝ) (α := ℂ)
private noncomputable local instance {N : ℕ} : NormedAlgebra ℚ (LMatH N) :=
  Matrix.linftyOpNormedAlgebra (n := Fin N) (R := ℚ) (α := ℂ)
private noncomputable local instance {N : ℕ} : NormedSpace ℂ (LMatH N) :=
  NormedAlgebra.toNormedSpace (LMatH N)
private noncomputable local instance {N : ℕ} : NormedSpace ℝ (LMatH N) :=
  NormedAlgebra.toNormedSpace (LMatH N)

private local instance LMatH_finiteDimensional {N : ℕ} : FiniteDimensional ℝ (LMatH N) := by
  let e : Matrix (Fin N) (Fin N) ℂ ≃ₗ[ℝ] LMatH N := LinearEquiv.refl ℝ _
  exact Module.Finite.equiv e

private local instance LMatH_completeSpace {N : ℕ} : CompleteSpace (LMatH N) :=
  FiniteDimensional.complete ℝ (LMatH N)

private lemma LMatH_norm_eq {N : ℕ} (a : LMatH N) : ‖a‖ = ‖a.val‖ := rfl
private lemma LMatH_add_val {N : ℕ} (a b : LMatH N) : (a + b).val = a.val + b.val := rfl
private lemma LMatH_sub_val {N : ℕ} (a b : LMatH N) : (a - b).val = a.val - b.val := rfl
private lemma LMatH_mul_val {N : ℕ} (a b : LMatH N) : (a * b).val = a.val * b.val := rfl
private lemma LMatH_mk_val {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : (LMatH.mk A).val = A := rfl
private lemma LMatH_one_val {N : ℕ} : (1 : LMatH N).val = 1 := rfl
private lemma LMatH_zero_val {N : ℕ} : (0 : LMatH N).val = 0 := rfl
private lemma LMatH_rsmul_val {N : ℕ} (r : ℝ) (a : LMatH N) :
    (r • a).val = (r : ℂ) • a.val := rfl

private lemma LMatH_val_continuous (N : ℕ) :
    Continuous (LMatH.val : LMatH N → Matrix (Fin N) (Fin N) ℂ) := by
  have hpi : ∀ i j : Fin N, Continuous (fun a : LMatH N => a.val i j) := by
    intro i j
    refine Metric.continuous_iff.mpr fun a ε hε => ⟨ε, hε, fun b hb => ?_⟩
    have hdist : ‖b.val - a.val‖ < ε := by
      rw [dist_eq_norm, LMatH_norm_eq, LMatH_sub_val] at hb; exact hb
    have hle : ‖(b.val - a.val) i j‖ ≤ ‖b.val - a.val‖ := by
      have h1 : ‖(b.val - a.val) i j‖ ≤ ∑ c : Fin N, ‖(b.val - a.val) i c‖ :=
        Finset.single_le_sum (fun c _ => norm_nonneg _) (Finset.mem_univ j)
      have h2 : ∑ c : Fin N, ‖(b.val - a.val) i c‖ ≤ ‖b.val - a.val‖ := by
        rw [Matrix.linfty_opNorm_def]
        have hsup : (∑ c : Fin N, ‖(b.val - a.val) i c‖₊) ≤
            Finset.univ.sup (fun r : Fin N => ∑ c : Fin N, ‖(b.val - a.val) r c‖₊) :=
          Finset.le_sup (f := fun r : Fin N => ∑ c : Fin N, ‖(b.val - a.val) r c‖₊) (Finset.mem_univ i)
        simpa only [NNReal.coe_sum, coe_nnnorm] using NNReal.coe_le_coe.mpr hsup
      linarith
    rw [dist_eq_norm]
    exact lt_of_le_of_lt hle hdist
  exact continuous_pi fun i => continuous_pi fun j => hpi i j

private lemma LMatH_mk_continuous (N : ℕ) :
    Continuous (LMatH.mk : Matrix (Fin N) (Fin N) ℂ → LMatH N) := by
  rw [continuous_iff_continuousAt]
  intro A₀
  rw [ContinuousAt, Metric.nhds_basis_ball.tendsto_right_iff]
  intro ε hε
  have hcont_sup : ∀ (s : Finset (Fin N)) (f : Fin N → Matrix (Fin N) (Fin N) ℂ → NNReal),
      (∀ r ∈ s, Continuous (f r)) → Continuous (fun A => s.sup (fun r => f r A)) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sup_empty]; exact continuous_const
    | insert a s ha ih =>
      simp only [Finset.sup_insert]
      exact (hf a (Finset.mem_insert_self a s)).sup
        (ih fun r hr => hf r (Finset.mem_insert_of_mem hr))
  have hnorm_cont : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => ‖A - A₀‖) := by
    have heq : (fun A : Matrix (Fin N) (Fin N) ℂ => ‖A - A₀‖) =
        fun A => (((Finset.univ : Finset (Fin N)).sup
          (fun r : Fin N => ∑ c : Fin N, ‖(A - A₀) r c‖₊) : NNReal) : ℝ) := by
      funext A; exact Matrix.linfty_opNorm_def (A - A₀)
    rw [heq]
    refine NNReal.continuous_coe.comp (hcont_sup _ _ fun r _ => ?_)
    refine continuous_finsetSum _ fun c _ => continuous_nnnorm.comp ?_
    show Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => A r c - A₀ r c)
    have hrow : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => A r) := continuous_apply r
    exact ((continuous_apply c).comp hrow).sub continuous_const
  have hmem : {A : Matrix (Fin N) (Fin N) ℂ | ‖A - A₀‖ < ε} ∈ 𝓝 A₀ := by
    have hopen : IsOpen {A : Matrix (Fin N) (Fin N) ℂ | ‖A - A₀‖ < ε} :=
      isOpen_lt hnorm_cont continuous_const
    refine hopen.mem_nhds ?_
    simpa [sub_self] using hε
  filter_upwards [hmem] with A hA
  simpa only [Metric.mem_ball, dist_eq_norm, LMatH_norm_eq, LMatH_sub_val, LMatH_mk_val] using hA

private lemma LMatH_exp_val {N : ℕ} (a : LMatH N) :
    (NormedSpace.exp a : LMatH N).val = NormedSpace.exp a.val := by
  have h1 : NormedSpace.exp a =
      ∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • a ^ n := by
    rw [NormedSpace.exp_eq_tsum ℂ]
  have h2 : NormedSpace.exp a.val =
      ∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • a.val ^ n := by
    rw [NormedSpace.exp_eq_tsum ℂ]
  rw [h1, h2]
  rfl

private def RMatH (d : ℕ) : Type := Matrix (Fin d) (Fin d) ℝ
private def RMatH.mk {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : RMatH d := A
private def RMatH.val {d : ℕ} (a : RMatH d) : Matrix (Fin d) (Fin d) ℝ := a

private noncomputable local instance {d : ℕ} : NormedRing (RMatH d) :=
  Matrix.linftyOpNormedRing (n := Fin d) (α := ℝ)
private noncomputable local instance {d : ℕ} : NormedAlgebra ℝ (RMatH d) :=
  Matrix.linftyOpNormedAlgebra (n := Fin d) (R := ℝ) (α := ℝ)
private noncomputable local instance {d : ℕ} : NormedAlgebra ℚ (RMatH d) :=
  Matrix.linftyOpNormedAlgebra (n := Fin d) (R := ℚ) (α := ℝ)
private noncomputable local instance {d : ℕ} : NormedSpace ℝ (RMatH d) :=
  NormedAlgebra.toNormedSpace (RMatH d)

private local instance RMatH_finiteDimensional {d : ℕ} : FiniteDimensional ℝ (RMatH d) := by
  let e : Matrix (Fin d) (Fin d) ℝ ≃ₗ[ℝ] RMatH d := LinearEquiv.refl ℝ _
  exact Module.Finite.equiv e

private local instance RMatH_completeSpace {d : ℕ} : CompleteSpace (RMatH d) :=
  FiniteDimensional.complete ℝ (RMatH d)

private lemma RMatH_exp_val {d : ℕ} (a : RMatH d) :
    letI := Matrix.linftyOpNormedRing (n := Fin d) (α := ℝ)
    letI := Matrix.linftyOpNormedAlgebra (n := Fin d) (R := ℝ) (α := ℝ)
    (NormedSpace.exp a : RMatH d).val = NormedSpace.exp a.val := by
  let _ := Matrix.linftyOpNormedRing (n := Fin d) (α := ℝ)
  let _ := Matrix.linftyOpNormedAlgebra (n := Fin d) (R := ℝ) (α := ℝ)
  rw [NormedSpace.exp_eq_tsum ℝ, NormedSpace.exp_eq_tsum ℝ]
  rfl

private lemma RMatH_val_continuous (d : ℕ) :
    Continuous (RMatH.val : RMatH d → Matrix (Fin d) (Fin d) ℝ) := by
  have hpi : ∀ i j : Fin d, Continuous (fun a : RMatH d => a.val i j) := by
    intro i j
    refine Metric.continuous_iff.mpr fun a ε hε => ⟨ε, hε, fun b hb => ?_⟩
    have hdist : ‖b.val - a.val‖ < ε := by
      rw [dist_eq_norm] at hb; exact hb
    have hle : ‖(b.val - a.val) i j‖ ≤ ‖b.val - a.val‖ := by
      have h1 : ‖(b.val - a.val) i j‖ ≤ ∑ c : Fin d, ‖(b.val - a.val) i c‖ :=
        Finset.single_le_sum (fun c _ => norm_nonneg _) (Finset.mem_univ j)
      have h2 : ∑ c : Fin d, ‖(b.val - a.val) i c‖ ≤ ‖b.val - a.val‖ := by
        rw [Matrix.linfty_opNorm_def]
        have hsup : (∑ c : Fin d, ‖(b.val - a.val) i c‖₊) ≤
            Finset.univ.sup (fun r : Fin d => ∑ c : Fin d, ‖(b.val - a.val) r c‖₊) :=
          Finset.le_sup (f := fun r : Fin d => ∑ c : Fin d, ‖(b.val - a.val) r c‖₊) (Finset.mem_univ i)
        simpa only [NNReal.coe_sum, coe_nnnorm] using NNReal.coe_le_coe.mpr hsup
      linarith
    rw [dist_eq_norm]
    exact lt_of_le_of_lt hle hdist
  exact continuous_pi fun i => continuous_pi fun j => hpi i j

/-! ### 2. Duhamel's Derivative of the Matrix Exponential -/

private lemma LMatH_analyticAt_exp {N : ℕ} (X : LMatH N) :
    AnalyticAt ℝ (NormedSpace.exp : LMatH N → LMatH N) X := by
  apply NormedSpace.analyticAt_exp_of_mem_ball X
  rw [NormedSpace.expSeries_radius_eq_top ℝ (LMatH N)]
  exact edist_lt_top X 0

private lemma LMatH_hasStrictFDerivAt_exp {N : ℕ} (X : LMatH N) :
    HasStrictFDerivAt (NormedSpace.exp : LMatH N → LMatH N)
      (fderiv ℝ (NormedSpace.exp : LMatH N → LMatH N) X) X :=
  (LMatH_analyticAt_exp X).hasStrictFDerivAt

private lemma LMatH_exp_mul_commute {N : ℕ} {A B : LMatH N} (h : Commute A B) :
    NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B :=
  NormedSpace.exp_add_of_commute h

private lemma LMatH_hasDerivAt_exp_smul {N : ℕ} (A : LMatH N) (s : ℝ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A)) (A * NormedSpace.exp (s • A)) s := by
  have h := hasStrictFDerivAt_exp_smul_const (𝕂 := ℝ) A s
  have hd := h.hasFDerivAt.hasDerivAt
  have hcomm : Commute A (NormedSpace.exp (s • A)) :=
    (Commute.smul_right (Commute.refl A) s).exp_right
  have heq : (NormedSpace.exp (s • A) • ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) A) 1 =
      A * NormedSpace.exp (s • A) := by
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, one_smul, smul_eq_mul]
    exact hcomm.eq.symm
  exact heq ▸ hd

private lemma LMatH_duhamel_integral {N : ℕ} (X H : LMatH N) :
    fderiv ℝ (NormedSpace.exp : LMatH N → LMatH N) X H =
      NormedSpace.exp X *
        ∫ s in (0 : ℝ)..1, NormedSpace.exp ((-s) • X) * H * NormedSpace.exp (s • X) := by
  -- Step 1: For every t : ℝ, `exp(X + t H) - exp(X) = t • ∫ s in 0..1, exp((1 - s) • X) * H * exp(s • (X + t • H))`
  have hdiff_eq : ∀ t : ℝ,
      NormedSpace.exp (X + t • H) - NormedSpace.exp X =
        t • ∫ s in (0 : ℝ)..1,
          NormedSpace.exp ((1 - s) • X) * H * NormedSpace.exp (s • (X + t • H)) := by
    intro t
    let f : ℝ → LMatH N := fun s =>
      NormedSpace.exp ((1 - s) • X) * NormedSpace.exp (s • (X + t • H))
    let f' : ℝ → LMatH N := fun s =>
      t • (NormedSpace.exp ((1 - s) • X) * H * NormedSpace.exp (s • (X + t • H)))
    have hderiv : ∀ s : ℝ, HasDerivAt f (f' s) s := by
      intro s
      have h1 : HasDerivAt (fun u : ℝ => NormedSpace.exp ((1 - u) • X))
          (-(X * NormedSpace.exp ((1 - s) • X))) s := by
        have ha : HasDerivAt (fun u : ℝ => 1 - u) (-1) s := (hasDerivAt_id s).const_sub 1
        have hb := (LMatH_hasDerivAt_exp_smul X (1 - s)).scomp s ha
        simpa [Function.comp_def, neg_one_smul] using hb
      have h2 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • (X + t • H)))
          ((X + t • H) * NormedSpace.exp (s • (X + t • H))) s :=
        LMatH_hasDerivAt_exp_smul (X + t • H) s
      have hmul := h1.mul h2
      have hcomm : X * NormedSpace.exp ((1 - s) • X) = NormedSpace.exp ((1 - s) • X) * X :=
        (Commute.smul_right (Commute.refl X) (1 - s)).exp_right.eq
      convert hmul using 1
      dsimp only [f']
      rw [hcomm]
      simp only [neg_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
      abel
    have hcont : Continuous f' := by
      dsimp only [f']
      refine Continuous.smul (continuous_const : Continuous fun _ : ℝ => t) ?_
      refine ((NormedSpace.exp_continuous.comp
        ((continuous_const.sub continuous_id).smul continuous_const)).mul continuous_const).mul ?_
      exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hderiv s) (hcont.intervalIntegrable 0 1)
    have hf0 : f 0 = NormedSpace.exp X := by simp [f]
    have hf1 : f 1 = NormedSpace.exp (X + t • H) := by simp [f]
    rw [hf1, hf0] at hftc
    rw [← hftc]
    dsimp only [f']
    exact intervalIntegral.integral_smul t _
  -- Step 2: `t ↦ ∫ s in 0..1, exp((1 - s) • X) * H * exp(s • (X + t • H))` is continuous at `0`.
  let G : ℝ → ℝ → LMatH N := fun t s =>
    NormedSpace.exp ((1 - s) • X) * H * NormedSpace.exp (s • (X + t • H))
  have hG_cont : Continuous (Function.uncurry G) := by
    refine ((NormedSpace.exp_continuous.comp
      ((continuous_const.sub continuous_snd).smul continuous_const)).mul continuous_const).mul ?_
    exact NormedSpace.exp_continuous.comp
      (continuous_snd.smul (continuous_const.add (continuous_fst.smul continuous_const)))
  have hI_tend : Tendsto (fun t : ℝ => ∫ s in (0 : ℝ)..1, G t s) (𝓝 0)
      (𝓝 (∫ s in (0 : ℝ)..1, G 0 s)) := by
    have hcont_I : Continuous (fun t : ℝ => ∫ s in (0 : ℝ)..1, G t s) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG_cont 0 1
    exact hcont_I.continuousAt.tendsto
  -- Step 3: Deduce `HasDerivAt (fun t : ℝ => exp (X + t • H)) (∫ s in 0..1, G 0 s) 0`.
  have hdir : HasDerivAt (fun t : ℝ => NormedSpace.exp (X + t • H))
      (∫ s in (0 : ℝ)..1, G 0 s) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hev : (fun t : ℝ => t⁻¹ • (NormedSpace.exp (X + t • H) - NormedSpace.exp X)) =ᶠ[𝓝[≠] 0]
        (fun t : ℝ => ∫ s in (0 : ℝ)..1, G t s) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hdiff_eq t, smul_smul, inv_mul_cancel₀ ht, one_smul]
    have h0 : (fun t : ℝ => NormedSpace.exp (X + t • H)) 0 = NormedSpace.exp X := by simp
    simpa [h0] using (hI_tend.mono_left nhdsWithin_le_nhds).congr' hev.symm
  -- Step 4: Match with `fderiv ℝ exp X H` via chain rule.
  have hchain : HasDerivAt (fun t : ℝ => NormedSpace.exp (X + t • H))
      (fderiv ℝ (NormedSpace.exp : LMatH N → LMatH N) X H) 0 := by
    have hline : HasDerivAt (fun t : ℝ => X + t • H) H 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const H).const_add X
    have hf : HasFDerivAt (NormedSpace.exp : LMatH N → LMatH N)
        (fderiv ℝ (NormedSpace.exp : LMatH N → LMatH N) X) (X + (0 : ℝ) • H) := by
      simpa using (LMatH_hasStrictFDerivAt_exp X).hasFDerivAt
    exact hf.comp_hasDerivAt 0 hline
  have heq_int : fderiv ℝ (NormedSpace.exp : LMatH N → LMatH N) X H =
      ∫ s in (0 : ℝ)..1, G 0 s := hchain.unique hdir
  rw [heq_int]
  -- Step 5: Factor out `exp X` on the left: `exp((1 - s) • X) = exp X * exp((-s) • X)`.
  have hfac : ∀ s : ℝ, G 0 s =
      NormedSpace.exp X * (NormedSpace.exp ((-s) • X) * H * NormedSpace.exp (s • X)) := by
    intro s
    dsimp only [G]
    simp only [zero_smul, add_zero]
    have hsplit : (1 - s) • X = X + (-s) • X := by rw [sub_smul, one_smul, neg_smul, sub_eq_add_neg]
    have hcomm : Commute X ((-s) • X) := Commute.smul_right (Commute.refl X) (-s)
    rw [hsplit, LMatH_exp_mul_commute hcomm]
    simp only [mul_assoc]
  simp_rw [hfac]
  let mulL : LMatH N →L[ℝ] LMatH N := ContinuousLinearMap.mul ℝ (LMatH N) (NormedSpace.exp X)
  have hint : IntervalIntegrable
      (fun s : ℝ => NormedSpace.exp ((-s) • X) * H * NormedSpace.exp (s • X)) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact ((NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)).mul
      continuous_const).mul (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))
  exact mulL.intervalIntegral_comp_comm hint

private lemma RMatH_integral_exp_neg_smul {d : ℕ} (A : RMatH d) :
    (∫ s in (0 : ℝ)..1, NormedSpace.exp ((-s) • A)).val = dexpSeries d A.val 1 := by
  let _ := Matrix.linftyOpNormedRing (n := Fin d) (α := ℝ)
  let _ := Matrix.linftyOpNormedAlgebra (n := Fin d) (R := ℝ) (α := ℝ)
  -- Express `∫_0^1 exp((-s) • A)` via term-by-term integration of `exp_eq_tsum`.
  have h1 : ∀ s : ℝ, NormedSpace.exp ((-s) • A) =
      ∑' k : ℕ, (((-s) ^ k / (k.factorial : ℝ)) • A ^ k) := by
    intro s
    rw [NormedSpace.exp_eq_tsum ℝ]
    refine tsum_congr fun k => ?_
    rw [smul_pow, smul_smul, div_eq_inv_mul]
  have htsum : ∫ s in (0 : ℝ)..1, NormedSpace.exp ((-s) • A) =
      ∑' k : ℕ, ∫ s in (0 : ℝ)..1, (((-s) ^ k / (k.factorial : ℝ)) • A ^ k) := by
    simp_rw [h1]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hmeas : ∀ k : ℕ, AEStronglyMeasurable
        (fun s : ℝ => ((-s) ^ k / (k.factorial : ℝ)) • A ^ k)
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) := fun k =>
      ((((continuous_neg.pow k).div_const _).smul continuous_const).aestronglyMeasurable)
    have hbound : ∑' k : ℕ, ∫⁻ s in Set.Ioc (0 : ℝ) 1,
        ‖((-s) ^ k / (k.factorial : ℝ)) • A ^ k‖ₑ ∂volume ≠ ⊤ := by
      have hterm : ∀ k : ℕ, ∫⁻ s in Set.Ioc (0 : ℝ) 1,
          ‖((-s) ^ k / (k.factorial : ℝ)) • A ^ k‖ₑ ∂volume ≤
          ENNReal.ofReal ((‖A‖ ^ k + 1) / (k.factorial : ℝ)) := by
        intro k
        have hle_s : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
            ‖((-s) ^ k / (k.factorial : ℝ)) • A ^ k‖ ≤ (‖A‖ ^ k + 1) / (k.factorial : ℝ) := by
          intro s hs
          rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg,
            abs_of_pos (by exact_mod_cast Nat.factorial_pos k : (0 : ℝ) < (k.factorial : ℝ)),
            abs_of_pos hs.1]
          have hs1 : s ^ k ≤ 1 := pow_le_one₀ hs.1.le hs.2
          have hpow : ‖A ^ k‖ ≤ ‖A‖ ^ k + 1 := by
            cases k with
            | zero =>
              simp only [pow_zero]
              have h1le : ‖(1 : RMatH d)‖ ≤ 1 := by
                change ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ 1
                rw [Matrix.linfty_opNorm_def]
                have hnn : (0 : ℝ) ≤ 1 := zero_le_one
                rw [← NNReal.coe_mk 1 hnn, NNReal.coe_le_coe]
                refine Finset.sup_le fun r _ => ?_
                rw [Finset.sum_eq_single r]
                · simp
                · intro c _ hcr; simp [Ne.symm hcr]
                · intro hr; exact (hr (Finset.mem_univ r)).elim
              linarith
            | succ m =>
              have hp : ‖A ^ (m + 1)‖ ≤ ‖A‖ ^ (m + 1) := norm_pow_le' (a := A) (Nat.succ_pos m)
              linarith
          have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
          calc s ^ k / (k.factorial : ℝ) * ‖A ^ k‖
              ≤ 1 / (k.factorial : ℝ) * (‖A‖ ^ k + 1) :=
                mul_le_mul (div_le_div_of_nonneg_right hs1 hfac.le) hpow (norm_nonneg _) (by positivity)
            _ = (‖A‖ ^ k + 1) / (k.factorial : ℝ) := by ring
        calc ∫⁻ s in Set.Ioc (0 : ℝ) 1, ‖((-s) ^ k / (k.factorial : ℝ)) • A ^ k‖ₑ ∂volume
            ≤ ∫⁻ _s in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal ((‖A‖ ^ k + 1) / (k.factorial : ℝ)) ∂volume := by
              refine setLIntegral_mono_ae (by fun_prop) (Filter.Eventually.of_forall fun s hs => ?_)
              rw [← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (hle_s s hs)
          _ = ENNReal.ofReal ((‖A‖ ^ k + 1) / (k.factorial : ℝ)) := by
              simp [Real.volume_Ioc]
      have hsum_real : Summable (fun k : ℕ => (‖A‖ ^ k + 1) / (k.factorial : ℝ)) := by
        have h1s := Real.summable_pow_div_factorial ‖A‖
        have h2s := Real.summable_pow_div_factorial (1 : ℝ)
        have heq : (fun k : ℕ => (‖A‖ ^ k + 1) / (k.factorial : ℝ)) =
            fun k => ‖A‖ ^ k / (k.factorial : ℝ) + (1 : ℝ) ^ k / (k.factorial : ℝ) := by
          funext k; simp [add_div]
        rw [heq]; exact h1s.add h2s
      have hlt : ∑' k : ℕ, ∫⁻ s in Set.Ioc (0 : ℝ) 1,
          ‖((-s) ^ k / (k.factorial : ℝ)) • A ^ k‖ₑ ∂volume < ⊤ := by
        calc ∑' k : ℕ, ∫⁻ s in Set.Ioc (0 : ℝ) 1,
              ‖((-s) ^ k / (k.factorial : ℝ)) • A ^ k‖ₑ ∂volume
            ≤ ∑' k : ℕ, ENNReal.ofReal ((‖A‖ ^ k + 1) / (k.factorial : ℝ)) :=
              ENNReal.tsum_le_tsum hterm
          _ = ENNReal.ofReal (∑' k : ℕ, (‖A‖ ^ k + 1) / (k.factorial : ℝ)) :=
              (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum_real).symm
          _ < ⊤ := ENNReal.ofReal_lt_top
      exact hlt.ne
    have hts := MeasureTheory.integral_tsum hmeas hbound
    refine hts.trans (tsum_congr fun k => ?_)
    exact (intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)).symm
  rw [htsum]
  have hterm_int : ∀ k : ℕ,
      ∫ s in (0 : ℝ)..1, (((-s) ^ k / (k.factorial : ℝ)) • A ^ k) =
        ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) • A ^ k := by
    intro k
    rw [intervalIntegral.integral_smul_const]
    congr 1
    have heq : (fun s : ℝ => (-s) ^ k / (k.factorial : ℝ)) =
        fun s => ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * s ^ k := by
      funext s; rw [neg_eq_neg_one_mul, mul_pow]; ring
    rw [heq, intervalIntegral.integral_const_mul]
    have hpow_int : ∫ s in (0 : ℝ)..1, s ^ k = (1 : ℝ) / ((k : ℝ) + 1) := by
      have hderiv : ∀ s : ℝ, HasDerivAt (fun u : ℝ => u ^ (k + 1) / ((k : ℝ) + 1)) (s ^ k) s := by
        intro s
        have h1 := (hasDerivAt_pow (k + 1) s).div_const ((k : ℝ) + 1)
        convert h1 using 1
        have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
        push_cast; field_simp [hne]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hderiv s) ((continuous_pow k).intervalIntegrable 0 1)
      simp only [one_pow, zero_pow (Nat.succ_ne_zero k), zero_div, sub_zero] at hftc
      exact hftc
    rw [hpow_int, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    field_simp
  simp_rw [hterm_int]
  rfl

private lemma dexpBasisMat_apply_coord (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (y v : Fin M.dim → ℝ) :
    let Xcoord : (Fin M.dim → ℝ) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun u => ∑ a : Fin M.dim, (u a : ℂ) • T a
    fderiv ℝ (NormedSpace.exp : LMatH M.repDim → LMatH M.repDim)
        (LMatH.mk (Xcoord y)) (LMatH.mk (Xcoord v)) =
      NormedSpace.exp (LMatH.mk (Xcoord y)) *
        LMatH.mk (Xcoord ((dexpBasisMat T (Xcoord y) 1).mulVec v)) := by
  intro Xcoord
  rw [LMatH_duhamel_integral]
  congr 1
  -- Set `X = Xcoord y`, `A = adBasisMat T X`.
  let X : LMatH M.repDim := LMatH.mk (Xcoord y)
  let A : RMatH M.dim := RMatH.mk (adBasisMat T (Xcoord y))
  -- Step 1: `matAd (Xcoord y) (Xcoord w) = Xcoord ((adBasisMat T (Xcoord y)).mulVec w)`.
  have had_coord : ∀ w : Fin M.dim → ℝ,
      matAd (Xcoord y) (Xcoord w) = Xcoord ((adBasisMat T (Xcoord y)).mulVec w) := by
    intro w
    have hmem : matAd (Xcoord y) (Xcoord w) ∈ Submodule.span ℝ (Set.range T) := by
      have hexp_ad : matAd (Xcoord y) (Xcoord w) =
          ∑ a : Fin M.dim, ∑ b : Fin M.dim, ((y a * w b : ℝ) : ℂ) • matAd (T a) (T b) := by
        dsimp only [Xcoord, matAd]
        have h1 : (∑ i : Fin M.dim, (y i : ℂ) • T i) * (∑ j : Fin M.dim, (w j : ℂ) • T j) =
            ∑ i : Fin M.dim, ∑ j : Fin M.dim, ((y i * w j : ℝ) : ℂ) • (T i * T j) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
        have h2 : (∑ j : Fin M.dim, (w j : ℂ) • T j) * (∑ i : Fin M.dim, (y i : ℂ) • T i) =
            ∑ i : Fin M.dim, ∑ j : Fin M.dim, ((y i * w j : ℝ) : ℂ) • (T j * T i) := by
          rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul, mul_comm]
        rw [h1, h2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => (smul_sub _ _ _).symm
      rw [hexp_ad]
      refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
      exact Submodule.smul_mem _ (y a * w b) (hclosed a b)
    have hspan_expand : ∀ Z ∈ Submodule.span ℝ (Set.range T),
        Z = Xcoord (fun a => frobInner (T a) Z) := by
      intro Z hZ
      refine Submodule.span_induction
        (p := fun U _ => U = Xcoord (fun a => frobInner (T a) U)) ?_ ?_ ?_ ?_ hZ
      · rintro _ ⟨b, rfl⟩
        dsimp only [Xcoord]
        rw [Finset.sum_eq_single b]
        · have h1 := horth b b; simp only [ite_true] at h1; rw [h1]; simp
        · intro a _ hab; rw [horth a b, ite_eq_right_iff.mpr fun h => (hab h).elim]; simp
        · intro hb; exact (hb (Finset.mem_univ b)).elim
      · dsimp only [Xcoord]
        have hf0 : ∀ a, frobInner (T a) 0 = 0 := fun a => by unfold frobInner; simp
        simp [hf0]
      · intro U V _ _ hU hV
        dsimp only [Xcoord] at hU hV ⊢
        have hadd : ∀ a, frobInner (T a) (U + V) = frobInner (T a) U + frobInner (T a) V := by
          intro a; unfold frobInner; rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
        simp_rw [hadd, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
        rw [← hU, ← hV]
      · intro r U _ hU
        dsimp only [Xcoord] at hU ⊢
        have hsm : ∀ a, frobInner (T a) (r • U) = r * frobInner (T a) U := by
          intro a; unfold frobInner
          change (((T a)ᴴ * ((r : ℂ) • U)).trace).re = r * (((T a)ᴴ * U).trace).re
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im]; ring
        simp_rw [hsm, Complex.ofReal_mul, mul_smul, ← Finset.smul_sum]
        rw [← hU]; rfl
    rw [hspan_expand _ hmem]
    congr 1; funext a
    rw [Matrix.mulVec, dotProduct]
    dsimp only [adBasisMat]
    have hlin : frobInner (T a) (matAd (Xcoord y) (Xcoord w)) =
        ∑ b : Fin M.dim, w b * frobInner (T a) (matAd (Xcoord y) (T b)) := by
      have hm : matAd (Xcoord y) (Xcoord w) =
          ∑ b : Fin M.dim, (w b : ℂ) • matAd (Xcoord y) (T b) := by
        dsimp only [Xcoord, matAd]
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      rw [hm]
      unfold frobInner
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hlin]
    refine Finset.sum_congr rfl fun b _ => by ring
  -- Step 2: Continuous linear map `L_v : RMatH M.dim →L[ℝ] LMatH M.repDim`, `B ↦ Xcoord (B.val.mulVec v)`.
  let XcoordL : (Fin M.dim → ℝ) →L[ℝ] LMatH M.repDim :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u => LMatH.mk (Xcoord u)
        map_add' := fun u₁ u₂ => by
          change Xcoord (u₁ + u₂) = Xcoord u₁ + Xcoord u₂
          dsimp only [Xcoord]
          simp_rw [Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r u => by
          change Xcoord (r • u) = (r : ℂ) • Xcoord u
          dsimp only [Xcoord]
          simp_rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul, ← Finset.smul_sum] }
  let L_v : RMatH M.dim →L[ℝ] LMatH M.repDim :=
    LinearMap.toContinuousLinearMap
      { toFun := fun B => XcoordL (B.val.mulVec v)
        map_add' := fun B₁ B₂ => by
          change XcoordL ((B₁.val + B₂.val).mulVec v) = _
          rw [Matrix.add_mulVec, map_add]
        map_smul' := fun r B => by
          change XcoordL ((r • B.val).mulVec v) = _
          rw [Matrix.smul_mulVec, map_smul]; rfl }
  -- Step 3: Prove `exp((-s) • X) * Xcoord v * exp(s • X) = L_v (exp((-s) • A))` for all `s : ℝ`.
  have hconj : ∀ s : ℝ,
      NormedSpace.exp ((-s) • X) * LMatH.mk (Xcoord v) * NormedSpace.exp (s • X) =
        L_v (NormedSpace.exp ((-s) • A)) := by
    intro s
    let g : ℝ → LMatH M.repDim := fun u =>
      NormedSpace.exp (u • X) * L_v (NormedSpace.exp ((-u) • A)) * NormedSpace.exp ((-u) • X)
    have hg_deriv : ∀ u : ℝ, HasDerivAt g 0 u := by
      intro u
      have h1 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X))
          (X * NormedSpace.exp (u • X)) u := LMatH_hasDerivAt_exp_smul X u
      have h2 : HasDerivAt (fun t : ℝ => L_v (NormedSpace.exp ((-t) • A)))
          (L_v (-(A * NormedSpace.exp ((-u) • A)))) u := by
        have hneg : HasDerivAt (fun t : ℝ => -t) (-1) u := (hasDerivAt_id u).neg
        have hexpA : HasDerivAt (fun t : ℝ => NormedSpace.exp ((-t) • A))
            (-(A * NormedSpace.exp ((-u) • A))) u := by
          have ha := hasStrictFDerivAt_exp_smul_const (𝕂 := ℝ) A (-u)
          have hd := ha.hasFDerivAt.hasDerivAt
          have hcommA : Commute A (NormedSpace.exp ((-u) • A)) :=
            (Commute.smul_right (Commute.refl A) (-u)).exp_right
          have heqA : (NormedSpace.exp ((-u) • A) • ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) A) 1 =
              A * NormedSpace.exp ((-u) • A) := by
            simp only [smul_apply, ContinuousLinearMap.smulRight_apply,
              one_apply_eq_self, one_smul, smul_eq_mul]
            exact hcommA.eq.symm
          have hd' : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A))
              (A * NormedSpace.exp ((-u) • A)) (-u) := heqA ▸ hd
          have hc := hd'.scomp u hneg
          simpa [Function.comp_def, neg_one_smul] using hc
        exact L_v.hasFDerivAt.comp_hasDerivAt u hexpA
      have h3 : HasDerivAt (fun t : ℝ => NormedSpace.exp ((-t) • X))
          (-(X * NormedSpace.exp ((-u) • X))) u := by
        have hneg : HasDerivAt (fun t : ℝ => -t) (-1) u := (hasDerivAt_id u).neg
        have hc := (LMatH_hasDerivAt_exp_smul X (-u)).scomp u hneg
        simpa [Function.comp_def, neg_one_smul] using hc
      have h12 := h1.mul h2
      have h123 := h12.mul h3
      convert h123 using 1
      -- Show that `X * W - W * X = matAd X W = L_v (A * B)` where `W = L_v B`.
      let B : RMatH M.dim := NormedSpace.exp ((-u) • A)
      have hcomm1 : X * NormedSpace.exp (u • X) = NormedSpace.exp (u • X) * X :=
        (Commute.smul_right (Commute.refl X) u).exp_right.eq
      have hLv_AB : L_v (-(A * B)) = -(X * L_v B - L_v B * X) := by
        rw [map_neg]
        congr 1
        have h1' : (L_v (A * B)).val = Xcoord ((A.val * B.val).mulVec v) := rfl
        have h2' : (X * L_v B - L_v B * X).val =
            matAd (Xcoord y) (Xcoord (B.val.mulVec v)) := rfl
        show (L_v (A * B)).val = (X * L_v B - L_v B * X).val
        rw [h1', h2', had_coord (B.val.mulVec v), Matrix.mulVec_mulVec]
        rfl
      change (0 : LMatH M.repDim) =
        (X * NormedSpace.exp (u • X) * L_v B +
          NormedSpace.exp (u • X) * L_v (-(A * B))) * NormedSpace.exp ((-u) • X) +
        NormedSpace.exp (u • X) * L_v B * -(X * NormedSpace.exp ((-u) • X))
      rw [hcomm1, hLv_AB]
      simp only [mul_neg, neg_mul, mul_sub, sub_mul, add_mul, mul_assoc]
      abel
    have hg_const : g s = g 0 :=
      is_const_of_deriv_eq_zero (fun u => (hg_deriv u).differentiableAt)
        (fun u => (hg_deriv u).deriv) s 0
    have hg0 : g 0 = LMatH.mk (Xcoord v) := by
      dsimp only [g, L_v, XcoordL]
      have h0X : (0 : ℝ) • X = 0 := zero_smul ℝ X
      have h0A : (-(0 : ℝ)) • A = 0 := by rw [neg_zero, zero_smul]
      have h0Xn : (-(0 : ℝ)) • X = 0 := by rw [neg_zero, zero_smul]
      rw [h0X, h0A, h0Xn, NormedSpace.exp_zero, NormedSpace.exp_zero, one_mul, mul_one]
      change LMatH.mk (Xcoord ((1 : Matrix (Fin M.dim) (Fin M.dim) ℝ).mulVec v)) = _
      rw [Matrix.one_mulVec]
    have hmul_eq : NormedSpace.exp (s • X) * L_v (NormedSpace.exp ((-s) • A)) *
        NormedSpace.exp ((-s) • X) = LMatH.mk (Xcoord v) := hg_const.trans hg0
    have hinvL : NormedSpace.exp ((-s) • X) * NormedSpace.exp (s • X) = 1 := by
      rw [← LMatH_exp_mul_commute (Commute.smul_left (Commute.smul_right (Commute.refl X) s) (-s)),
        ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
    calc NormedSpace.exp ((-s) • X) * LMatH.mk (Xcoord v) * NormedSpace.exp (s • X)
        = NormedSpace.exp ((-s) • X) *
            (NormedSpace.exp (s • X) * L_v (NormedSpace.exp ((-s) • A)) * NormedSpace.exp ((-s) • X)) *
            NormedSpace.exp (s • X) := by rw [hmul_eq]
      _ = (NormedSpace.exp ((-s) • X) * NormedSpace.exp (s • X)) *
            L_v (NormedSpace.exp ((-s) • A)) *
            (NormedSpace.exp ((-s) • X) * NormedSpace.exp (s • X)) := by
          simp only [mul_assoc]
      _ = L_v (NormedSpace.exp ((-s) • A)) := by rw [hinvL, one_mul, mul_one]
  have hconj' : ∀ s : ℝ,
      NormedSpace.exp ((-s) • LMatH.mk (Xcoord y)) * LMatH.mk (Xcoord v) *
          NormedSpace.exp (s • LMatH.mk (Xcoord y)) =
        L_v (NormedSpace.exp ((-s) • A)) := hconj
  simp_rw [hconj']
  have hintA : IntervalIntegrable (fun s : ℝ => NormedSpace.exp ((-s) • A)) volume 0 1 :=
    (NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)).intervalIntegrable 0 1
  exact (L_v.intervalIntegral_comp_comm hintA).trans (by
    change LMatH.mk (Xcoord ((∫ s in (0 : ℝ)..1, NormedSpace.exp ((-s) • A)).val.mulVec v)) =
      LMatH.mk (Xcoord ((dexpBasisMat T (Xcoord y) 1).mulVec v))
    rw [RMatH_integral_exp_neg_smul A]
    rfl)

/-! ### 3. Bi-Invariance and Inversion-Invariance of `M.haarProb` -/

private lemma haarProb_isMulRightInvariant_lh (M : PCMGroupRep) :
    M.haarProb.IsMulRightInvariant := by
  refine ⟨fun g => ?_⟩
  have hleft : (Measure.map (· * g) M.haarProb).IsMulLeftInvariant := by
    refine ⟨fun h => ?_⟩
    rw [Measure.map_map (measurable_const_mul h) (measurable_mul_const g)]
    have heq : ((fun x : M.G => h * x) ∘ (fun x : M.G => x * g)) =
        ((fun x : M.G => x * g) ∘ (fun x : M.G => h * x)) :=
      funext fun x => (mul_assoc h x g).symm
    rw [heq, ← Measure.map_map (measurable_mul_const g) (measurable_const_mul h),
      MeasureTheory.map_mul_left_eq_self]
  have hfin : IsFiniteMeasure (Measure.map (· * g) M.haarProb) :=
    Measure.isFiniteMeasure_map M.haarProb (· * g)
  have hsmul := Measure.isMulLeftInvariant_eq_smul
    (Measure.map (· * g) M.haarProb) M.haarProb
  have huniv : (Measure.map (· * g) M.haarProb) Set.univ = 1 := by
    rw [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  have hc : Measure.haarScalarFactor (Measure.map (· * g) M.haarProb) M.haarProb = 1 := by
    have h1 := congrArg (fun ν : Measure M.G => ν Set.univ) hsmul
    simp only [Measure.smul_apply, measure_univ, huniv, ENNReal.smul_def, smul_eq_mul, mul_one] at h1
    exact_mod_cast h1.symm
  rw [hsmul, hc, one_smul]

private lemma haarProb_isInvInvariant_lh (M : PCMGroupRep) :
    M.haarProb.IsInvInvariant := by
  have : M.haarProb.IsMulRightInvariant := haarProb_isMulRightInvariant_lh M
  refine ⟨?_⟩
  have hleft : (Measure.map Inv.inv M.haarProb).IsMulLeftInvariant := by
    refine ⟨fun h => ?_⟩
    rw [Measure.map_map (measurable_const_mul h) measurable_inv]
    have heq : ((fun x : M.G => h * x) ∘ Inv.inv) = (Inv.inv ∘ (fun x : M.G => x * h⁻¹)) :=
      funext fun x => by simp
    rw [heq, ← Measure.map_map measurable_inv (measurable_mul_const h⁻¹),
      MeasureTheory.map_mul_right_eq_self]
  have hfin : IsFiniteMeasure (Measure.map Inv.inv M.haarProb) :=
    Measure.isFiniteMeasure_map M.haarProb Inv.inv
  have hsmul := Measure.isMulLeftInvariant_eq_smul
    (Measure.map Inv.inv M.haarProb) M.haarProb
  have huniv : (Measure.map Inv.inv M.haarProb) Set.univ = 1 := by
    rw [Measure.map_apply measurable_inv MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hc : Measure.haarScalarFactor (Measure.map Inv.inv M.haarProb) M.haarProb = 1 := by
    have h1 := congrArg (fun ν : Measure M.G => ν Set.univ) hsmul
    simp only [Measure.smul_apply, measure_univ, huniv, ENNReal.smul_def, smul_eq_mul, mul_one] at h1
    exact_mod_cast h1.symm
  rw [Measure.inv_def, hsmul, hc, one_smul]

private lemma haarProb_fubini_local_left_inv (M : PCMGroupRep)
    (W₀ : Set M.G) (hW₀_open : IsOpen W₀)
    (μ_loc : Measure M.G) [IsFiniteMeasure μ_loc]
    (hμ_loc_left_inv : ∀ (a : M.G) (F : M.G → ℝ≥0∞), Measurable F →
      (∀ x, x ∉ W₀ → F x = 0) → (∀ x, a * x ∉ W₀ → F x = 0) →
      ∫⁻ x, F x ∂μ_loc = ∫⁻ z, F (a⁻¹ * z) ∂μ_loc)
    (A : Set M.G) (hA_meas : MeasurableSet A) (hA_sub : A ⊆ W₀) :
    μ_loc A * M.haarProb W₀ = μ_loc W₀ * M.haarProb A := by
  have : M.haarProb.IsMulRightInvariant := haarProb_isMulRightInvariant_lh M
  have : M.haarProb.IsInvInvariant := haarProb_isInvInvariant_lh M
  let f : M.G → ℝ≥0∞ := Set.indicator A 1
  let h : M.G → ℝ≥0∞ := Set.indicator W₀ 1
  have hf_meas : Measurable f := measurable_const.indicator hA_meas
  have hh_meas : Measurable h := measurable_const.indicator hW₀_open.measurableSet
  have hprod_meas : Measurable (fun p : M.G × M.G => f p.1 * h (p.2 * p.1)) :=
    (hf_meas.comp measurable_fst).mul (hh_meas.comp (measurable_snd.mul measurable_fst))
  have hWay1 : ∫⁻ x, (∫⁻ y, f x * h (y * x) ∂M.haarProb) ∂μ_loc =
      μ_loc A * M.haarProb W₀ := by
    have hinner : ∀ x : M.G, ∫⁻ y, f x * h (y * x) ∂M.haarProb = f x * M.haarProb W₀ := by
      intro x
      rw [lintegral_const_mul (f x) (show Measurable (fun y : M.G => h (y * x)) from
        hh_meas.comp (measurable_mul_const x))]
      congr 1
      rw [lintegral_mul_right_eq_self h x]
      simp [h, lintegral_indicator hW₀_open.measurableSet]
    simp_rw [hinner]
    rw [lintegral_mul_const _ hf_meas]
    simp [f, lintegral_indicator hA_meas]
  have hWay2 : ∫⁻ x, (∫⁻ y, f x * h (y * x) ∂M.haarProb) ∂μ_loc =
      μ_loc W₀ * M.haarProb A := by
    rw [lintegral_lintegral_swap hprod_meas.aemeasurable]
    have hshift : ∀ y : M.G,
        ∫⁻ x, f x * h (y * x) ∂μ_loc = ∫⁻ z, f (y⁻¹ * z) * h z ∂μ_loc := by
      intro y
      have hF_meas : Measurable (fun x : M.G => f x * h (y * x)) :=
        hf_meas.mul (hh_meas.comp (measurable_const_mul y))
      have h1 : ∀ x, x ∉ W₀ → f x * h (y * x) = 0 := fun x hx => by
        have hxA : x ∉ A := fun hA => hx (hA_sub hA)
        simp [f, Set.indicator_of_notMem hxA]
      have h2 : ∀ x, y * x ∉ W₀ → f x * h (y * x) = 0 := fun x hx => by
        simp [h, Set.indicator_of_notMem hx]
      have hstep := hμ_loc_left_inv y (fun x => f x * h (y * x)) hF_meas h1 h2
      simpa [mul_inv_cancel_left] using hstep
    simp_rw [hshift]
    have hprod_meas2 : Measurable (fun p : M.G × M.G => f (p.1⁻¹ * p.2) * h p.2) :=
      (hf_meas.comp ((measurable_inv.comp measurable_fst).mul measurable_snd)).mul
        (hh_meas.comp measurable_snd)
    rw [lintegral_lintegral_swap hprod_meas2.aemeasurable]
    have hinner2 : ∀ z : M.G, ∫⁻ y, f (y⁻¹ * z) * h z ∂M.haarProb = M.haarProb A * h z := by
      intro z
      rw [lintegral_mul_const (h z) (show Measurable (fun y : M.G => f (y⁻¹ * z)) from
        hf_meas.comp (measurable_inv.mul_const z))]
      congr 1
      have hinv_eq : ∫⁻ y, f (y⁻¹ * z) ∂M.haarProb = ∫⁻ y, f (y * z) ∂M.haarProb :=
        lintegral_inv_eq_self (fun y => f (y * z))
      rw [hinv_eq, lintegral_mul_right_eq_self f z]
      simp [f, lintegral_indicator hA_meas]
    simp_rw [hinner2]
    rw [lintegral_const_mul _ hh_meas]
    simp [h, lintegral_indicator hW₀_open.measurableSet, mul_comm]
  exact hWay1.symm.trans hWay2

/-! ### 4. Main Local Exponential Haar Chart & Density Theorem -/

private lemma frobInner_Xcoord_eq (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (y : Fin M.dim → ℝ) (a : Fin M.dim) :
    frobInner (T a) (∑ b : Fin M.dim, (y b : ℂ) • T b) = y a := by
  unfold frobInner
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  rw [Finset.sum_eq_single a]
  · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]
    have h1 := horth a a
    unfold frobInner at h1
    simp only [ite_true] at h1
    rw [h1]; ring
  · intro b _ hba
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]
    have h0 := horth a b
    unfold frobInner at h0
    rw [ite_eq_right_iff.mpr fun h => (hba h.symm).elim] at h0
    rw [h0]; ring
  · intro ha; exact (ha (Finset.mem_univ a)).elim

private lemma frobNormSq_Xcoord_eq (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (y : Fin M.dim → ℝ) :
    frobNormSq (∑ a : Fin M.dim, (y a : ℂ) • T a) = ∑ a : Fin M.dim, (y a) ^ 2 := by
  unfold frobNormSq frobInner
  rw [Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  have h := frobInner_Xcoord_eq M T horth y a
  unfold frobInner at h
  rw [h]; ring

/-- Local exponential Haar density theorem (`§4`): for every `M : PCMGroupRep` with orthonormal
real tangent Lie-algebra basis `T`, there exists an open neighborhood `W₀` of `1 : M.G` and a
radius `r₀ > 0` with a measurable local homeomorphism `ψ : W₀ ≃ₜ Metric.ball (0 : Fin M.dim → ℝ) r₀`
(inverse `expMap y` with `M.ρ (expMap y) = exp(∑_a y_a T_a)`), positive Jacobian
`det (dexpBasisMat T (Xcoord y) 1) > 0` on `Metric.ball 0 r₀`, and a constant `c₀ > 0` such that
`Measure.map ψ (M.haarProb.restrict W₀)` equals
`(volume.restrict (Metric.ball 0 r₀)).withDensity (fun y => ENNReal.ofReal (c₀ * max 0 (det dexp(y))))`. -/
public theorem exists_local_exp_haar_chart (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
      X ∈ Submodule.span ℝ (Set.range T))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T)) :
    ∃ (r₀ : ℝ) (_ : 0 < r₀) (W₀ : Set M.G) (_ : IsOpen W₀) (_ : (1 : M.G) ∈ W₀)
      (ψ : M.G → (Fin M.dim → ℝ)) (expMap : (Fin M.dim → ℝ) → M.G)
      (c₀ : ℝ) (_ : 0 < c₀),
      Measurable ψ ∧
      ContinuousOn ψ W₀ ∧
      Continuous expMap ∧
      ψ 1 = 0 ∧
      expMap 0 = 1 ∧
      (∀ y : Fin M.dim → ℝ,
        M.ρ (expMap y) = NormedSpace.exp (∑ a : Fin M.dim, (y a : ℂ) • T a)) ∧
      Set.MapsTo ψ W₀ (Metric.ball 0 r₀) ∧
      Set.MapsTo expMap (Metric.ball 0 r₀) W₀ ∧
      (∀ g ∈ W₀, expMap (ψ g) = g) ∧
      (∀ y ∈ Metric.ball (0 : Fin M.dim → ℝ) r₀, ψ (expMap y) = y) ∧
      (∀ y ∈ Metric.ball (0 : Fin M.dim → ℝ) r₀,
        0 < (dexpBasisMat T (∑ a : Fin M.dim, (y a : ℂ) • T a) 1).det) ∧
      Measure.map ψ (M.haarProb.restrict W₀) =
        (volume.restrict (Metric.ball (0 : Fin M.dim → ℝ) r₀)).withDensity
          (fun y => ENNReal.ofReal (c₀ *
            max 0 ((dexpBasisMat T (∑ a : Fin M.dim, (y a : ℂ) • T a) 1).det))) := by
  let Xcoord : (Fin M.dim → ℝ) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun y => ∑ a : Fin M.dim, (y a : ℂ) • T a
  have hXcoord_mem : ∀ y, Xcoord y ∈ Submodule.span ℝ (Set.range T) := fun y =>
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ (y a) (Submodule.subset_span ⟨a, rfl⟩)
  -- Step 1: Define `expMap : (Fin M.dim → ℝ) → M.G` via `lie_exp_mem_range`, and prove continuity.
  have hexp_exists : ∀ y : Fin M.dim → ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp (Xcoord y) :=
    fun y => lie_exp_mem_range M T horth hexp (Xcoord y) (hXcoord_mem y)
  let expMap : (Fin M.dim → ℝ) → M.G := fun y => Classical.choose (hexp_exists y)
  have hexpMap_spec : ∀ y, M.ρ (expMap y) = NormedSpace.exp (Xcoord y) :=
    fun y => Classical.choose_spec (hexp_exists y)
  have hexpMap_zero : expMap 0 = 1 := M.ρ_faithful <| by
    rw [hexpMap_spec 0, map_one]
    have h0 : Xcoord 0 = 0 := by dsimp only [Xcoord]; simp
    rw [h0, NormedSpace.exp_zero]
  have hXcoordL_cont : Continuous (fun y : Fin M.dim → ℝ => LMatH.mk (Xcoord y)) :=
    continuous_finsetSum _ fun a _ =>
      ((continuous_apply a).smul continuous_const : Continuous fun y : Fin M.dim → ℝ =>
        y a • LMatH.mk (T a))
  have hexpMap_cont : Continuous expMap := by
    have h_emb : Topology.IsInducing M.ρ :=
      (M.ρ_continuous.isClosedEmbedding M.ρ_faithful).isInducing
    rw [h_emb.continuous_iff]
    have heq : M.ρ ∘ expMap = fun y => (NormedSpace.exp (LMatH.mk (Xcoord y))).val :=
      funext fun y => by rw [Function.comp_apply, hexpMap_spec y, LMatH_exp_val]; rfl
    rw [heq]
    exact (LMatH_val_continuous M.repDim).comp (NormedSpace.exp_continuous.comp hXcoordL_cont)
  -- Step 2: Construct `Φ(A) = exp (π_g A) * exp (π_perp A)` on `LMatH M.repDim` and invert it near `0`.
  let coordL : LMatH M.repDim →L[ℝ] (Fin M.dim → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A a => frobInner (T a) A.val
        map_add' := fun A B => by
          funext a; simp only [Pi.add_apply]; unfold frobInner
          rw [LMatH_add_val, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
        map_smul' := fun r A => by
          funext a; simp only [Pi.smul_apply, smul_eq_mul]; unfold frobInner
          change ((T a)ᴴ * ((r : ℂ) • A.val)).trace.re = r * ((T a)ᴴ * A.val).trace.re
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im]; ring }
  let XcoordL : (Fin M.dim → ℝ) →L[ℝ] LMatH M.repDim :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y => LMatH.mk (Xcoord y)
        map_add' := fun y₁ y₂ => by
          change Xcoord (y₁ + y₂) = Xcoord y₁ + Xcoord y₂
          dsimp only [Xcoord]
          simp_rw [Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r y => by
          change Xcoord (r • y) = (r : ℂ) • Xcoord y
          dsimp only [Xcoord]
          simp_rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul, ← Finset.smul_sum] }
  have hcoord_Xcoord : ∀ y : Fin M.dim → ℝ, coordL (XcoordL y) = y := fun y =>
    funext fun a => frobInner_Xcoord_eq M T horth y a
  let π_g : LMatH M.repDim →L[ℝ] LMatH M.repDim := XcoordL.comp coordL
  let π_perp : LMatH M.repDim →L[ℝ] LMatH M.repDim :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A => A - π_g A
        map_add' := fun A B => by rw [map_add]; abel
        map_smul' := fun r A => by simp [map_smul, smul_sub] }
  have hπ_g_Xcoord : ∀ y, π_g (XcoordL y) = XcoordL y := fun y => by
    change XcoordL (coordL (XcoordL y)) = XcoordL y; rw [hcoord_Xcoord]
  have hπ_perp_Xcoord : ∀ y, π_perp (XcoordL y) = 0 := fun y => by
    change XcoordL y - π_g (XcoordL y) = 0; rw [hπ_g_Xcoord, sub_self]
  have hcoord_π_perp : ∀ A : LMatH M.repDim, coordL (π_perp A) = 0 := fun A => by
    change coordL (A - XcoordL (coordL A)) = 0
    rw [map_sub, hcoord_Xcoord, sub_self]
  let Φ : LMatH M.repDim → LMatH M.repDim :=
    fun A => NormedSpace.exp (π_g A) * NormedSpace.exp (π_perp A)
  have hΦ_Xcoord : ∀ y, Φ (XcoordL y) = NormedSpace.exp (XcoordL y) := fun y => by
    dsimp only [Φ]; rw [hπ_g_Xcoord, hπ_perp_Xcoord, NormedSpace.exp_zero, mul_one]
  have hΦ_zero : Φ 0 = 1 := by dsimp only [Φ]; simp
  have hΦ_strict_zero :
      HasStrictFDerivAt Φ (ContinuousLinearEquiv.refl ℝ (LMatH M.repDim)).toContinuousLinearMap 0 := by
    have h1 : HasStrictFDerivAt (fun A : LMatH M.repDim => NormedSpace.exp (π_g A)) π_g 0 := by
      have h0 : HasStrictFDerivAt (NormedSpace.exp : LMatH M.repDim → LMatH M.repDim)
          (ContinuousLinearMap.id ℝ (LMatH M.repDim)) (π_g 0) := by
        rw [map_zero]; exact hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := LMatH M.repDim)
      exact (ContinuousLinearMap.id_comp π_g) ▸ h0.comp 0 π_g.hasStrictFDerivAt
    have h2 : HasStrictFDerivAt (fun A : LMatH M.repDim => NormedSpace.exp (π_perp A)) π_perp 0 := by
      have h0 : HasStrictFDerivAt (NormedSpace.exp : LMatH M.repDim → LMatH M.repDim)
          (ContinuousLinearMap.id ℝ (LMatH M.repDim)) (π_perp 0) := by
        rw [map_zero]; exact hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := LMatH M.repDim)
      exact (ContinuousLinearMap.id_comp π_perp) ▸ h0.comp 0 π_perp.hasStrictFDerivAt
    have hprod := (isBoundedBilinearMap_mul (𝕜 := ℝ) (A := LMatH M.repDim)).hasStrictFDerivAt
      (NormedSpace.exp (π_g 0), NormedSpace.exp (π_perp 0))
    have hcomp := hprod.comp (0 : LMatH M.repDim) (h1.prodMk h2)
    have hder_eq :
        ((isBoundedBilinearMap_mul (𝕜 := ℝ) (A := LMatH M.repDim)).deriv
            (NormedSpace.exp (π_g 0), NormedSpace.exp (π_perp 0))).comp (π_g.prod π_perp) =
          (ContinuousLinearEquiv.refl ℝ (LMatH M.repDim)).toContinuousLinearMap := by
      ext A
      simp only [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.comp_apply,
        IsBoundedBilinearMap.deriv_apply, map_zero, NormedSpace.exp_zero]
      change (1 : LMatH M.repDim) * π_perp A + π_g A * 1 = A
      rw [one_mul, mul_one]
      change (A - π_g A) + π_g A = A
      abel
    exact hder_eq ▸ hcomp
  let eΦ := hΦ_strict_zero.toOpenPartialHomeomorph Φ
  have h0_mem : (0 : LMatH M.repDim) ∈ eΦ.source := hΦ_strict_zero.mem_toOpenPartialHomeomorph_source
  -- Step 3: Continuity of `y ↦ det (dexpBasisMat T (Xcoord y) 1)` and value `1` at `0`.
  let ρ_raw : (Fin M.dim → ℝ) → ℝ := fun y => (dexpBasisMat T (Xcoord y) 1).det
  have hρ_zero : ρ_raw 0 = 1 := by
    dsimp only [ρ_raw, dexpBasisMat, dexpSeries]
    have hA0 : adBasisMat T (Xcoord 0) = (0 : Matrix (Fin M.dim) (Fin M.dim) ℝ) := by
      ext a b
      have h0 : Xcoord 0 = 0 := by dsimp only [Xcoord]; simp
      dsimp only [adBasisMat]; rw [h0]; unfold matAd frobInner; simp
    have htsum0 : (letI := Matrix.linftyOpNormedRing (n := Fin M.dim) (α := ℝ)
        ∑' k : ℕ, ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) • (0 : Matrix (Fin M.dim) (Fin M.dim) ℝ) ^ k) =
        (1 : Matrix (Fin M.dim) (Fin M.dim) ℝ) := by
      let _ := Matrix.linftyOpNormedRing (n := Fin M.dim) (α := ℝ)
      rw [tsum_eq_single 0]
      · simp
      · intro k hk; rw [zero_pow hk, smul_zero]
    rw [hA0]
    have hdet1 : (letI := Matrix.linftyOpNormedRing (n := Fin M.dim) (α := ℝ)
        ∑' k : ℕ, ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) •
          (0 : Matrix (Fin M.dim) (Fin M.dim) ℝ) ^ k).det = 1 := by
      rw [htsum0, Matrix.det_one]
    exact hdet1
  have hρ_cont : Continuous ρ_raw := by
    have hA_cont : Continuous (fun y : Fin M.dim → ℝ => RMatH.mk (adBasisMat T (Xcoord y))) := by
      let linA : (Fin M.dim → ℝ) →ₗ[ℝ] RMatH M.dim :=
        { toFun := fun y => RMatH.mk (adBasisMat T (Xcoord y))
          map_add' := fun y₁ y₂ => by
            show (RMatH.mk (adBasisMat T (Xcoord (y₁ + y₂)))).val =
              (RMatH.mk (adBasisMat T (Xcoord y₁)) + RMatH.mk (adBasisMat T (Xcoord y₂))).val
            ext a b
            change frobInner (T a) (matAd (Xcoord (y₁ + y₂)) (T b)) =
              frobInner (T a) (matAd (Xcoord y₁) (T b)) + frobInner (T a) (matAd (Xcoord y₂) (T b))
            have hX : Xcoord (y₁ + y₂) = Xcoord y₁ + Xcoord y₂ := by
              dsimp only [Xcoord]
              simp_rw [Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
            rw [hX]; unfold matAd frobInner
            rw [Matrix.add_mul, Matrix.mul_add]
            have hsub : (Xcoord y₁ * T b + Xcoord y₂ * T b) - (T b * Xcoord y₁ + T b * Xcoord y₂) =
                (Xcoord y₁ * T b - T b * Xcoord y₁) + (Xcoord y₂ * T b - T b * Xcoord y₂) := by abel
            rw [hsub, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
          map_smul' := fun r y => by
            show (RMatH.mk (adBasisMat T (Xcoord (r • y)))).val =
              (r • RMatH.mk (adBasisMat T (Xcoord y))).val
            ext a b
            change frobInner (T a) (matAd (Xcoord (r • y)) (T b)) =
              r * frobInner (T a) (matAd (Xcoord y) (T b))
            have hX : Xcoord (r • y) = (r : ℂ) • Xcoord y := by
              dsimp only [Xcoord]
              simp_rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul, ← Finset.smul_sum]
            rw [hX]; unfold matAd frobInner
            rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Matrix.mul_smul, Matrix.trace_smul,
              smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring }
      exact linA.continuous_of_finiteDimensional
    have hdexp_cont : Continuous (fun y : Fin M.dim → ℝ => dexpBasisMat T (Xcoord y) 1) := by
      have heq : (fun y : Fin M.dim → ℝ => dexpBasisMat T (Xcoord y) 1) =
          fun y => (∫ s in (0 : ℝ)..1,
            NormedSpace.exp ((-s) • RMatH.mk (adBasisMat T (Xcoord y)))).val :=
        funext fun y => (RMatH_integral_exp_neg_smul (RMatH.mk (adBasisMat T (Xcoord y)))).symm
      rw [heq]
      refine (RMatH_val_continuous M.dim).comp ?_
      have hG : Continuous (Function.uncurry fun (y : Fin M.dim → ℝ) (s : ℝ) =>
          NormedSpace.exp ((-s) • RMatH.mk (adBasisMat T (Xcoord y)))) :=
        NormedSpace.exp_continuous.comp ((continuous_neg.comp continuous_snd).smul
          (hA_cont.comp continuous_fst))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG 0 1
    exact hdexp_cont.matrix_det
  -- Step 4: Choose `η > 0` so `{X ∈ 𝔤 | frobNormSq X < η²} ⊆ eΦ.source`, apply `cartan_local_exp_chart`.
  have hsource_nhds : eΦ.source ∈ 𝓝 (0 : LMatH M.repDim) := eΦ.open_source.mem_nhds h0_mem
  rcases Metric.mem_nhds_iff.mp hsource_nhds with ⟨δ_src, hδ_src_pos, hball_src⟩
  let η : ℝ := δ_src / (Real.sqrt (M.repDim : ℝ) + 1)
  have hη_pos : 0 < η := div_pos hδ_src_pos (by positivity)
  rcases cartan_local_exp_chart M T hskew horth hexp hspan η hη_pos with ⟨ε, hε_pos, hcartan⟩
  let U₁ : Set M.G := {g : M.G | frobNormSq (M.ρ g - 1) < ε ^ 2}
  have hU₁_open : IsOpen U₁ := by
    have hcont : Continuous (fun g : M.G => frobNormSq (M.ρ g - 1)) := by
      have heq : (fun g : M.G => frobNormSq (M.ρ g - 1)) =
          fun g => ∑ i : Fin M.repDim, ∑ j : Fin M.repDim, ‖(M.ρ g - 1) j i‖ ^ 2 := by
        funext g; unfold frobNormSq frobInner
        rw [Matrix.trace, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
          Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]; ring
      rw [heq]
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (continuous_norm.comp (((continuous_apply i).comp (continuous_apply j)).comp
          (M.ρ_continuous.sub continuous_const))).pow 2
    exact isOpen_lt hcont continuous_const
  have h1_U₁ : (1 : M.G) ∈ U₁ := by
    change frobNormSq (M.ρ 1 - 1) < ε ^ 2
    rw [map_one, sub_self]; unfold frobNormSq frobInner; simp [sq_pos_of_pos hε_pos]
  -- Every `g ∈ U₁` has `LMatH.mk (M.ρ g) ∈ eΦ.target` and `eΦ.symm (LMatH.mk (M.ρ g)) = XcoordL y`.
  have hlinfty_le_frob : ∀ A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      ‖LMatH.mk A‖ ≤ Real.sqrt (M.repDim : ℝ) * Real.sqrt (frobNormSq A) := by
    intro A
    have hfs : frobNormSq A = ∑ i : Fin M.repDim, ∑ j : Fin M.repDim, ‖A j i‖ ^ 2 := by
      unfold frobNormSq frobInner
      rw [Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
        Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]; ring
    have hrow : ∀ r : Fin M.repDim,
        (∑ c : Fin M.repDim, ‖A r c‖) ^ 2 ≤ (M.repDim : ℝ) * frobNormSq A := by
      intro r
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M.repDim))
        (fun _ => (1 : ℝ)) (fun c => ‖A r c‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hcs
      have hsub : ∑ c : Fin M.repDim, ‖A r c‖ ^ 2 ≤ frobNormSq A := by
        rw [hfs]
        refine Finset.sum_le_sum fun c _ => ?_
        exact Finset.single_le_sum (fun j _ => sq_nonneg ‖A j c‖) (Finset.mem_univ r)
      exact hcs.trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _))
    change ‖A‖ ≤ _
    rw [Matrix.linfty_opNorm_def]
    have hnn : 0 ≤ Real.sqrt (M.repDim : ℝ) * Real.sqrt (frobNormSq A) := by positivity
    rw [← NNReal.coe_mk _ hnn, NNReal.coe_le_coe]
    refine Finset.sup_le fun r _ => ?_
    rw [← NNReal.coe_le_coe]
    simp only [NNReal.coe_sum, coe_nnnorm, NNReal.coe_mk]
    have hsq : (∑ c : Fin M.repDim, ‖A r c‖) ^ 2 ≤
        (Real.sqrt (M.repDim : ℝ) * Real.sqrt (frobNormSq A)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (by rw [hfs]; positivity)]
      exact hrow r
    nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin M.repDim)))
      (fun c _ => norm_nonneg (A r c))]
  have hU₁_chart : ∀ g ∈ U₁, ∃ y : Fin M.dim → ℝ,
      XcoordL y ∈ eΦ.source ∧ M.ρ g = NormedSpace.exp (Xcoord y) ∧
      LMatH.mk (M.ρ g) ∈ eΦ.target ∧ eΦ.symm (LMatH.mk (M.ρ g)) = XcoordL y := by
    intro g hg
    rcases hcartan g hg with ⟨X, hXg, hXfrob, hXexp⟩
    have hX_expand : X = Xcoord (fun a => frobInner (T a) X) := by
      refine Submodule.span_induction
        (p := fun U _ => U = Xcoord (fun a => frobInner (T a) U)) ?_ ?_ ?_ ?_ hXg
      · rintro _ ⟨b, rfl⟩
        dsimp only [Xcoord]
        rw [Finset.sum_eq_single b]
        · have h1 := horth b b; simp only [ite_true] at h1; rw [h1]; simp
        · intro a _ hab; rw [horth a b, ite_eq_right_iff.mpr fun h => (hab h).elim]; simp
        · intro hb; exact (hb (Finset.mem_univ b)).elim
      · dsimp only [Xcoord]
        have hf0 : ∀ a, frobInner (T a) 0 = 0 := fun a => by unfold frobInner; simp
        simp [hf0]
      · intro U V _ _ hU hV
        dsimp only [Xcoord] at hU hV ⊢
        have hadd : ∀ a, frobInner (T a) (U + V) = frobInner (T a) U + frobInner (T a) V := by
          intro a; unfold frobInner; rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
        simp_rw [hadd, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
        rw [← hU, ← hV]
      · intro r U _ hU
        dsimp only [Xcoord] at hU ⊢
        have hsm : ∀ a, frobInner (T a) (r • U) = r * frobInner (T a) U := by
          intro a; unfold frobInner
          change (((T a)ᴴ * ((r : ℂ) • U)).trace).re = r * (((T a)ᴴ * U).trace).re
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im]; ring
        simp_rw [hsm, Complex.ofReal_mul, mul_smul, ← Finset.smul_sum]
        rw [← hU]; rfl
    let y : Fin M.dim → ℝ := fun a => frobInner (T a) X
    have hXeq : Xcoord y = X := hX_expand.symm
    have hXnorm : ‖XcoordL y‖ < δ_src := by
      change ‖LMatH.mk (Xcoord y)‖ < δ_src
      have h1 := hlinfty_le_frob (Xcoord y)
      rw [hXeq] at h1 ⊢
      have hsqrt : Real.sqrt (frobNormSq X) < η := by
        rw [Real.sqrt_lt' hη_pos]; exact hXfrob
      have hlt : Real.sqrt (M.repDim : ℝ) * Real.sqrt (frobNormSq X) < δ_src := by
        have hle1 : Real.sqrt (M.repDim : ℝ) * Real.sqrt (frobNormSq X) ≤
            (Real.sqrt (M.repDim : ℝ) + 1) * Real.sqrt (frobNormSq X) := by
          nlinarith [Real.sqrt_nonneg (frobNormSq X)]
        have hlt2 : (Real.sqrt (M.repDim : ℝ) + 1) * Real.sqrt (frobNormSq X) <
            (Real.sqrt (M.repDim : ℝ) + 1) * η :=
          mul_lt_mul_of_pos_left hsqrt (by positivity)
        have heq3 : (Real.sqrt (M.repDim : ℝ) + 1) * η = δ_src := by
          dsimp only [η]; field_simp
        linarith
      exact lt_of_le_of_lt h1 hlt
    have hsrc : XcoordL y ∈ eΦ.source := hball_src (by simpa [Metric.mem_ball, dist_zero_right] using hXnorm)
    have hΦeq : eΦ (XcoordL y) = LMatH.mk (M.ρ g) := by
      have h1 : eΦ (XcoordL y) = Φ (XcoordL y) := rfl
      rw [h1, hΦ_Xcoord y]
      show (NormedSpace.exp (XcoordL y)).val = M.ρ g
      rw [LMatH_exp_val, hXexp, ← hXeq]; rfl
    refine ⟨y, hsrc, by rw [hXeq]; exact hXexp, ?_, ?_⟩
    · rw [← hΦeq]; exact eΦ.map_source hsrc
    · rw [← hΦeq]; exact eΦ.left_inv hsrc
  -- Step 5: Pick `r₀ > 0` so `expMap '' ball 0 r₀ ⊆ U₁`, `XcoordL '' ball 0 r₀ ⊆ eΦ.source`, and `ρ_raw ≥ 1/2` on `closedBall 0 r₀`.
  have hball_open_cond :
      (expMap ⁻¹' U₁ ∩ XcoordL ⁻¹' eΦ.source ∩ ρ_raw ⁻¹' Set.Ioi (1 / 2 : ℝ)) ∈ 𝓝 (0 : Fin M.dim → ℝ) := by
    refine Filter.inter_mem (Filter.inter_mem ?_ ?_) ?_
    · exact (hU₁_open.preimage hexpMap_cont).mem_nhds (by simpa [hexpMap_zero] using h1_U₁)
    · exact (eΦ.open_source.preimage XcoordL.continuous).mem_nhds (by simpa [map_zero] using h0_mem)
    · exact (isOpen_Ioi.preimage hρ_cont).mem_nhds (by rw [Set.mem_preimage, Set.mem_Ioi, hρ_zero]; norm_num)
  rcases Metric.mem_nhds_iff.mp hball_open_cond with ⟨r₁, hr₁_pos, hr₁_sub⟩
  let r₀ : ℝ := r₁ / 2
  have hr₀_pos : 0 < r₀ := half_pos hr₁_pos
  have hr₀_sub : Metric.closedBall (0 : Fin M.dim → ℝ) r₀ ⊆
      expMap ⁻¹' U₁ ∩ XcoordL ⁻¹' eΦ.source ∩ ρ_raw ⁻¹' Set.Ioi (1 / 2 : ℝ) :=
    (Metric.closedBall_subset_ball (by dsimp only [r₀]; linarith : r₀ < r₁)).trans hr₁_sub
  -- Define `ψ : M.G → (Fin M.dim → ℝ)` and `W₀ : Set M.G`.
  let ψ_raw : M.G → (Fin M.dim → ℝ) := fun g => coordL (eΦ.symm (LMatH.mk (M.ρ g)))
  let W₀ : Set M.G := U₁ ∩ {g : M.G | ψ_raw g ∈ Metric.ball (0 : Fin M.dim → ℝ) r₀}
  have hψ_raw_contOn_U₁ : ContinuousOn ψ_raw U₁ := by
    have hcomp : ContinuousOn (fun g : M.G => eΦ.symm (LMatH.mk (M.ρ g))) U₁ := by
      refine eΦ.continuousOn_symm.comp
        ((LMatH_mk_continuous M.repDim).comp M.ρ_continuous).continuousOn fun g hg => ?_
      rcases hU₁_chart g hg with ⟨_, _, _, htgt, _⟩
      exact htgt
    exact coordL.continuous.comp_continuousOn hcomp
  have hW₀_open : IsOpen W₀ := by
    rw [isOpen_iff_mem_nhds]
    intro g hg
    have hpre : ψ_raw ⁻¹' Metric.ball (0 : Fin M.dim → ℝ) r₀ ∈ 𝓝[U₁] g :=
      (hψ_raw_contOn_U₁ g hg.1) (Metric.isOpen_ball.mem_nhds hg.2)
    rw [nhdsWithin_eq_nhds.mpr (hU₁_open.mem_nhds hg.1)] at hpre
    exact Filter.inter_mem (hU₁_open.mem_nhds hg.1) hpre
  -- Define total measurable `ψ` supported on `W₀`.
  let ψ : M.G → (Fin M.dim → ℝ) := Set.indicator W₀ ψ_raw
  have hψ_eq_on : Set.EqOn ψ ψ_raw W₀ := fun _ hg => Set.indicator_of_mem hg _
  have hψ_contOn : ContinuousOn ψ W₀ :=
    (hψ_raw_contOn_U₁.mono Set.inter_subset_left).congr hψ_eq_on
  have hψ_meas : Measurable ψ := by
    refine measurable_of_isOpen fun U hU => ?_
    have hsplit : ψ ⁻¹' U = (W₀ ∩ ψ_raw ⁻¹' U) ∪ (W₀ᶜ ∩ (fun _ : M.G => (0 : Fin M.dim → ℝ)) ⁻¹' U) := by
      ext g
      by_cases hg : g ∈ W₀
      · simp [ψ, hg]
      · simp [ψ, hg]
    rw [hsplit]
    refine MeasurableSet.union ?_ ?_
    · have hopen1 : IsOpen (W₀ ∩ ψ_raw ⁻¹' U) := by
        rw [isOpen_iff_mem_nhds]
        intro g ⟨hgW, hgU⟩
        have hpre : ψ_raw ⁻¹' U ∈ 𝓝[U₁] g :=
          (hψ_raw_contOn_U₁ g hgW.1) (hU.mem_nhds hgU)
        rw [nhdsWithin_eq_nhds.mpr (hU₁_open.mem_nhds hgW.1)] at hpre
        exact Filter.inter_mem (hW₀_open.mem_nhds hgW) hpre
      exact hopen1.measurableSet
    · exact hW₀_open.measurableSet.compl.inter (measurable_const hU.measurableSet)
  have hmaps_exp : Set.MapsTo expMap (Metric.ball 0 r₀) W₀ := by
    intro y hy
    have hmem := hr₀_sub (Metric.ball_subset_closedBall hy)
    have hexp_U₁ : expMap y ∈ U₁ := hmem.1.1
    have hX_src : XcoordL y ∈ eΦ.source := hmem.1.2
    have hψ_y : ψ_raw (expMap y) = y := by
      dsimp only [ψ_raw]
      have hΦeq : LMatH.mk (M.ρ (expMap y)) = eΦ (XcoordL y) := by
        change LMatH.mk (M.ρ (expMap y)) = Φ (XcoordL y)
        rw [hΦ_Xcoord y]
        show M.ρ (expMap y) = (NormedSpace.exp (XcoordL y)).val
        rw [LMatH_exp_val, hexpMap_spec y]; rfl
      rw [hΦeq, eΦ.left_inv hX_src, hcoord_Xcoord]
    refine ⟨hexp_U₁, ?_⟩
    show ψ_raw (expMap y) ∈ Metric.ball 0 r₀
    rwa [hψ_y]
  have h1_W₀ : (1 : M.G) ∈ W₀ := by
    rw [← hexpMap_zero]
    exact hmaps_exp (Metric.mem_ball_self hr₀_pos)
  have hmaps_ψ : Set.MapsTo ψ W₀ (Metric.ball 0 r₀) := fun g hg => by
    rw [hψ_eq_on hg]; exact hg.2
  have hleft_inv : ∀ g ∈ W₀, expMap (ψ g) = g := by
    intro g hg
    rw [hψ_eq_on hg]
    rcases hU₁_chart g hg.1 with ⟨y, _, hρg, _, hsymm⟩
    have hψg : ψ_raw g = y := by
      dsimp only [ψ_raw]; rw [hsymm, hcoord_Xcoord]
    rw [hψg]
    exact M.ρ_faithful (by rw [hexpMap_spec y, hρg])
  have hright_inv : ∀ y ∈ Metric.ball (0 : Fin M.dim → ℝ) r₀, ψ (expMap y) = y := by
    intro y hy
    have hW := hmaps_exp hy
    rw [hψ_eq_on hW]
    have hmem := hr₀_sub (Metric.ball_subset_closedBall hy)
    dsimp only [ψ_raw]
    have hΦeq : LMatH.mk (M.ρ (expMap y)) = eΦ (XcoordL y) := by
      change LMatH.mk (M.ρ (expMap y)) = Φ (XcoordL y)
      rw [hΦ_Xcoord y]
      show M.ρ (expMap y) = (NormedSpace.exp (XcoordL y)).val
      rw [LMatH_exp_val, hexpMap_spec y]; rfl
    rw [hΦeq, eΦ.left_inv hmem.1.2, hcoord_Xcoord]
  have hψ_one : ψ 1 = 0 := by
    rw [← hexpMap_zero]; exact hright_inv 0 (Metric.mem_ball_self hr₀_pos)
  have hρ_pos : ∀ y ∈ Metric.ball (0 : Fin M.dim → ℝ) r₀, 0 < ρ_raw y := fun y hy => by
    have h := (hr₀_sub (Metric.ball_subset_closedBall hy)).2
    rw [Set.mem_preimage, Set.mem_Ioi] at h
    linarith
  -- Step 6: Differentiability & Jacobian determinant of left translation `L_a(y) = ψ_raw (a * expMap y)`.
  have heΦ_symm_deriv : ∀ z ∈ Metric.ball (0 : Fin M.dim → ℝ) r₀,
      ∃ (e : LMatH M.repDim ≃L[ℝ] LMatH M.repDim),
        HasStrictFDerivAt eΦ.symm e.symm.toContinuousLinearMap
          (NormedSpace.exp (XcoordL z)) := by
    intro z hz
    have hmem := hr₀_sub (Metric.ball_subset_closedBall hz)
    have hdet_pos : 0 < (dexpBasisMat T (Xcoord z) 1).det := hρ_pos z hz
    -- Compute `HasStrictFDerivAt Φ DΦ (XcoordL z)` and show `DΦ` is a `ContinuousLinearEquiv`.
    let B : Matrix (Fin M.dim) (Fin M.dim) ℝ := dexpBasisMat T (Xcoord z) 1
    have hB_unit : IsUnit B.det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
    let DΦ_lin : LMatH M.repDim →ₗ[ℝ] LMatH M.repDim :=
      { toFun := fun H =>
          NormedSpace.exp (XcoordL z) * (XcoordL (B.mulVec (coordL H)) + π_perp H)
        map_add' := fun H₁ H₂ => by
          rw [map_add, Matrix.mulVec_add, map_add, map_add]
          rw [show XcoordL (B.mulVec (coordL H₁)) + XcoordL (B.mulVec (coordL H₂)) +
              (π_perp H₁ + π_perp H₂) =
              (XcoordL (B.mulVec (coordL H₁)) + π_perp H₁) +
              (XcoordL (B.mulVec (coordL H₂)) + π_perp H₂) by abel, mul_add]
        map_smul' := fun r H => by
          rw [map_smul, Matrix.mulVec_smul, map_smul, map_smul, ← smul_add, mul_smul_comm]; rfl }
    let DΦ_inv_lin : LMatH M.repDim →ₗ[ℝ] LMatH M.repDim :=
      { toFun := fun K =>
          let W := NormedSpace.exp (-(XcoordL z)) * K
          XcoordL (B⁻¹.mulVec (coordL W)) + π_perp W
        map_add' := fun K₁ K₂ => by
          simp only [mul_add, map_add, Matrix.mulVec_add]; abel
        map_smul' := fun r K => by
          simp only [mul_smul_comm, map_smul, Matrix.mulVec_smul, smul_add]; rfl }
    have hinv_exp1 : NormedSpace.exp (-(XcoordL z)) * NormedSpace.exp (XcoordL z) = 1 := by
      rw [← LMatH_exp_mul_commute (Commute.neg_left (Commute.refl _)), neg_add_cancel,
        NormedSpace.exp_zero]
    have hinv_exp2 : NormedSpace.exp (XcoordL z) * NormedSpace.exp (-(XcoordL z)) = 1 := by
      rw [← LMatH_exp_mul_commute (Commute.neg_right (Commute.refl _)), add_neg_cancel,
        NormedSpace.exp_zero]
    let DΦ_equiv : LMatH M.repDim ≃L[ℝ] LMatH M.repDim :=
      LinearEquiv.toContinuousLinearEquiv
        { toLinearMap := DΦ_lin
          invFun := DΦ_inv_lin
          left_inv := fun H => by
            dsimp only [DΦ_lin, DΦ_inv_lin, LinearMap.coe_mk, AddHom.coe_mk]
            have hW : NormedSpace.exp (-(XcoordL z)) *
                (NormedSpace.exp (XcoordL z) * (XcoordL (B.mulVec (coordL H)) + π_perp H)) =
                XcoordL (B.mulVec (coordL H)) + π_perp H := by
              rw [← mul_assoc, hinv_exp1, one_mul]
            rw [hW, map_add, hcoord_Xcoord, hcoord_π_perp, add_zero, Matrix.mulVec_mulVec,
              Matrix.nonsing_inv_mul B hB_unit, Matrix.one_mulVec, map_add, hπ_perp_Xcoord,
              zero_add]
            have hπ_idem : π_perp (π_perp H) = π_perp H := by
              change π_perp H - XcoordL (coordL (π_perp H)) = π_perp H
              rw [hcoord_π_perp, map_zero, sub_zero]
            rw [hπ_idem]
            change XcoordL (coordL H) + (H - XcoordL (coordL H)) = H
            abel
          right_inv := fun K => by
            dsimp only [DΦ_lin, DΦ_inv_lin, LinearMap.coe_mk, AddHom.coe_mk]
            set W := NormedSpace.exp (-(XcoordL z)) * K
            rw [map_add, hcoord_Xcoord, hcoord_π_perp, add_zero, Matrix.mulVec_mulVec,
              Matrix.mul_nonsing_inv B hB_unit, Matrix.one_mulVec, map_add, hπ_perp_Xcoord,
              zero_add]
            have hπ_idem : π_perp (π_perp W) = π_perp W := by
              change π_perp W - XcoordL (coordL (π_perp W)) = π_perp W
              rw [hcoord_π_perp, map_zero, sub_zero]
            rw [hπ_idem]
            have hdecomp : XcoordL (coordL W) + π_perp W = W := by
              change XcoordL (coordL W) + (W - XcoordL (coordL W)) = W; abel
            rw [hdecomp, ← mul_assoc, hinv_exp2, one_mul] }
    have hΦ_deriv : HasStrictFDerivAt Φ DΦ_equiv.toContinuousLinearMap (XcoordL z) := by
      have h1 : HasStrictFDerivAt (fun A : LMatH M.repDim => NormedSpace.exp (π_g A))
          ((fderiv ℝ (NormedSpace.exp : LMatH M.repDim → LMatH M.repDim) (XcoordL z)).comp π_g)
          (XcoordL z) := by
        have hA : HasStrictFDerivAt (NormedSpace.exp : LMatH M.repDim → LMatH M.repDim)
            (fderiv ℝ (NormedSpace.exp : LMatH M.repDim → LMatH M.repDim) (XcoordL z))
            (π_g (XcoordL z)) := by
          rw [hπ_g_Xcoord z]; exact LMatH_hasStrictFDerivAt_exp (XcoordL z)
        exact hA.comp (XcoordL z) π_g.hasStrictFDerivAt
      have h2 : HasStrictFDerivAt (fun A : LMatH M.repDim => NormedSpace.exp (π_perp A))
          π_perp (XcoordL z) := by
        have h0 : HasStrictFDerivAt (NormedSpace.exp : LMatH M.repDim → LMatH M.repDim)
            (ContinuousLinearMap.id ℝ (LMatH M.repDim)) (π_perp (XcoordL z)) := by
          rw [hπ_perp_Xcoord z]; exact hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := LMatH M.repDim)
        exact (ContinuousLinearMap.id_comp π_perp) ▸ h0.comp (XcoordL z) π_perp.hasStrictFDerivAt
      have hprod := (isBoundedBilinearMap_mul (𝕜 := ℝ) (A := LMatH M.repDim)).hasStrictFDerivAt
        (NormedSpace.exp (π_g (XcoordL z)), NormedSpace.exp (π_perp (XcoordL z)))
      have hcomp := hprod.comp (XcoordL z) (h1.prodMk h2)
      have hder_eq :
          ((isBoundedBilinearMap_mul (𝕜 := ℝ) (A := LMatH M.repDim)).deriv
              (NormedSpace.exp (π_g (XcoordL z)), NormedSpace.exp (π_perp (XcoordL z)))).comp
            (((fderiv ℝ (NormedSpace.exp : LMatH M.repDim → LMatH M.repDim) (XcoordL z)).comp π_g).prod π_perp) =
          DΦ_equiv.toContinuousLinearMap := by
        ext H
        simp only [ContinuousLinearMap.comp_apply,
          IsBoundedBilinearMap.deriv_apply, hπ_g_Xcoord, hπ_perp_Xcoord, NormedSpace.exp_zero]
        have hdu : fderiv ℝ (NormedSpace.exp : LMatH M.repDim → LMatH M.repDim)
              (XcoordL z) (XcoordL (coordL H)) =
            NormedSpace.exp (XcoordL z) * XcoordL (B.mulVec (coordL H)) :=
          dexpBasisMat_apply_coord M T horth hclosed z (coordL H)
        change NormedSpace.exp (XcoordL z) * π_perp H +
            fderiv ℝ (NormedSpace.exp : LMatH M.repDim → LMatH M.repDim) (XcoordL z) (XcoordL (coordL H)) * 1 =
          NormedSpace.exp (XcoordL z) * (XcoordL (B.mulVec (coordL H)) + π_perp H)
        rw [mul_one, hdu, mul_add, add_comm]
      exact hder_eq ▸ hcomp
    refine ⟨DΦ_equiv, ?_⟩
    have hΦ_eq_exp : Φ (XcoordL z) = NormedSpace.exp (XcoordL z) := hΦ_Xcoord z
    have hleft_ev : ∀ᶠ A in 𝓝 (XcoordL z), eΦ.symm (Φ A) = A := by
      filter_upwards [eΦ.open_source.mem_nhds hmem.1.2] with A hA
      exact eΦ.left_inv hA
    rw [← hΦ_eq_exp]
    exact hΦ_deriv.to_local_left_inverse hleft_ev
  -- Step 7: Local left-invariance of `μ_loc`.
  let ρ_nn : (Fin M.dim → ℝ) → ℝ := fun y => max 0 (ρ_raw y)
  have hρ_nn_eq : ∀ y ∈ Metric.ball (0 : Fin M.dim → ℝ) r₀, ρ_nn y = ρ_raw y := fun y hy =>
    max_eq_right (hρ_pos y hy).le
  have hρ_nn_cont : Continuous ρ_nn := continuous_const.max hρ_cont
  let ν : Measure (Fin M.dim → ℝ) :=
    (volume.restrict (Metric.ball (0 : Fin M.dim → ℝ) r₀)).withDensity
      (fun y => ENNReal.ofReal (ρ_nn y))
  let μ_loc : Measure M.G := Measure.map expMap ν
  have hν_fin : IsFiniteMeasure ν := by
    obtain ⟨Cρ, hCρ⟩ := (isCompact_closedBall (0 : Fin M.dim → ℝ) r₀).exists_bound_of_continuousOn
      hρ_nn_cont.continuousOn
    refine ⟨?_⟩
    dsimp only [ν]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ y in Metric.ball (0 : Fin M.dim → ℝ) r₀, ENNReal.ofReal (ρ_nn y) ∂volume
        ≤ ∫⁻ _y in Metric.ball (0 : Fin M.dim → ℝ) r₀, ENNReal.ofReal Cρ ∂volume := by
          refine setLIntegral_mono_ae (by fun_prop) (Filter.Eventually.of_forall fun y hy => ?_)
          have hb := hCρ y (Metric.ball_subset_closedBall hy)
          rw [Real.norm_eq_abs] at hb
          exact ENNReal.ofReal_le_ofReal (le_trans (le_abs_self _) hb)
      _ = ENNReal.ofReal Cρ * volume (Metric.ball (0 : Fin M.dim → ℝ) r₀) := by simp
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have hμ_loc_fin : IsFiniteMeasure μ_loc := Measure.isFiniteMeasure_map ν expMap
  have hμ_loc_left_inv : ∀ (a : M.G) (F : M.G → ℝ≥0∞), Measurable F →
      (∀ x, x ∉ W₀ → F x = 0) → (∀ x, a * x ∉ W₀ → F x = 0) →
      ∫⁻ x, F x ∂μ_loc = ∫⁻ z, F (a⁻¹ * z) ∂μ_loc := by
    intro a F hF_meas hF_W₀ hF_aW₀
    let D_a : Set (Fin M.dim → ℝ) :=
      Metric.ball (0 : Fin M.dim → ℝ) r₀ ∩ (fun y => a * expMap y) ⁻¹' W₀
    let D_ainv : Set (Fin M.dim → ℝ) :=
      Metric.ball (0 : Fin M.dim → ℝ) r₀ ∩ (fun z => a⁻¹ * expMap z) ⁻¹' W₀
    have hDa_open : IsOpen D_a :=
      Metric.isOpen_ball.inter (hW₀_open.preimage (continuous_const.mul hexpMap_cont))
    let L_a : (Fin M.dim → ℝ) → (Fin M.dim → ℝ) := fun y => ψ_raw (a * expMap y)
    have hLa_maps : Set.MapsTo L_a D_a D_ainv := by
      intro y hy
      have h1 : a * expMap y ∈ W₀ := hy.2
      have h2 : L_a y ∈ Metric.ball 0 r₀ := h1.2
      have h3 : expMap (L_a y) = a * expMap y := by
        dsimp only [L_a]; rw [← hψ_eq_on h1]; exact hleft_inv _ h1
      refine ⟨h2, ?_⟩
      change a⁻¹ * expMap (L_a y) ∈ W₀
      rw [h3, inv_mul_cancel_left]
      exact hmaps_exp hy.1
    have hLa_img : L_a '' D_a = D_ainv := by
      refine Set.Subset.antisymm (Set.image_subset_iff.mpr hLa_maps) fun z hz => ?_
      let y := ψ_raw (a⁻¹ * expMap z)
      have hy_ball : y ∈ Metric.ball 0 r₀ := hz.2.2
      have hexp_y : expMap y = a⁻¹ * expMap z := by
        dsimp only [y]; rw [← hψ_eq_on hz.2]; exact hleft_inv _ hz.2
      have ha_exp_y : a * expMap y = expMap z := by rw [hexp_y, mul_inv_cancel_left]
      have hy_Da : y ∈ D_a := ⟨hy_ball, by change a * expMap y ∈ W₀; rw [ha_exp_y]; exact hmaps_exp hz.1⟩
      refine ⟨y, hy_Da, ?_⟩
      change ψ_raw (a * expMap y) = z
      rw [ha_exp_y, ← hψ_eq_on (hmaps_exp hz.1), hright_inv z hz.1]
    have hLa_inj : Set.InjOn L_a D_a := by
      intro y₁ hy₁ y₂ hy₂ heq
      have h1 : expMap (L_a y₁) = a * expMap y₁ := by
        dsimp only [L_a]; rw [← hψ_eq_on hy₁.2]; exact hleft_inv _ hy₁.2
      have h2 : expMap (L_a y₂) = a * expMap y₂ := by
        dsimp only [L_a]; rw [← hψ_eq_on hy₂.2]; exact hleft_inv _ hy₂.2
      have h3 : expMap y₁ = expMap y₂ := mul_left_cancel (h1.symm.trans (by rw [heq]; exact h2))
      rw [← hright_inv y₁ hy₁.1, ← hright_inv y₂ hy₂.1, h3]
    -- Compute `HasFDerivAt L_a` and `|(fderiv ℝ L_a y).det| * ρ_raw (L_a y) = ρ_raw y` for `y ∈ D_a`.
    have hLa_deriv : ∀ y ∈ D_a,
        HasFDerivWithinAt L_a (fderiv ℝ L_a y) D_a y ∧
        |(fderiv ℝ L_a y).det| * ρ_raw (L_a y) = ρ_raw y := by
      intro y hy
      let z := L_a y
      have hz_ball : z ∈ Metric.ball 0 r₀ := (hLa_maps hy).1
      have hexp_z : expMap z = a * expMap y := by
        dsimp only [z, L_a]; rw [← hψ_eq_on hy.2]; exact hleft_inv _ hy.2
      have hρ_z : M.ρ a * NormedSpace.exp (Xcoord y) = NormedSpace.exp (Xcoord z) := by
        rw [← hexpMap_spec y, ← map_mul, ← hexp_z, hexpMap_spec z]
      rcases heΦ_symm_deriv z hz_ball with ⟨e_z, heΦ_z⟩
      -- `L_a` is differentiable at `y`: `L_a = coordL ∘ eΦ.symm ∘ (fun u => LMatH.mk (M.ρ a) * exp (XcoordL u))`.
      let mulA : LMatH M.repDim →L[ℝ] LMatH M.repDim :=
        ContinuousLinearMap.mul ℝ (LMatH M.repDim) (LMatH.mk (M.ρ a))
      have hmul_exp_deriv : HasFDerivAt (fun u : Fin M.dim → ℝ => mulA (NormedSpace.exp (XcoordL u)))
          (mulA.comp ((fderiv ℝ (NormedSpace.exp : LMatH M.repDim → LMatH M.repDim) (XcoordL y)).comp XcoordL)) y :=
        mulA.hasFDerivAt.comp y ((LMatH_hasStrictFDerivAt_exp (XcoordL y)).hasFDerivAt.comp y
          XcoordL.hasFDerivAt)
      have hval_at_y : mulA (NormedSpace.exp (XcoordL y)) = NormedSpace.exp (XcoordL z) := by
        show (LMatH.mk (M.ρ a) * NormedSpace.exp (XcoordL y)).val = (NormedSpace.exp (XcoordL z)).val
        rw [LMatH_mul_val, LMatH_mk_val, LMatH_exp_val, LMatH_exp_val]
        exact hρ_z
      have hLa_eq_comp : L_a = fun u => coordL (eΦ.symm (mulA (NormedSpace.exp (XcoordL u)))) := by
        funext u; dsimp only [L_a, ψ_raw, mulA]
        congr 2; show M.ρ (a * expMap u) = (LMatH.mk (M.ρ a) * NormedSpace.exp (XcoordL u)).val
        rw [map_mul, hexpMap_spec u, LMatH_mul_val, LMatH_mk_val, LMatH_exp_val]; rfl
      have hLa_hasFDeriv : HasFDerivAt L_a (fderiv ℝ L_a y) y := by
        have hcomp : HasFDerivAt (fun u => coordL (eΦ.symm (mulA (NormedSpace.exp (XcoordL u)))))
            (coordL.comp (e_z.symm.toContinuousLinearMap.comp
              (mulA.comp ((fderiv ℝ (NormedSpace.exp : LMatH M.repDim → LMatH M.repDim) (XcoordL y)).comp XcoordL)))) y := by
          rw [← hval_at_y] at heΦ_z
          exact coordL.hasFDerivAt.comp y (heΦ_z.hasFDerivAt.comp y hmul_exp_deriv)
        rw [hLa_eq_comp]
        exact hcomp.differentiableAt.hasFDerivAt
      -- Differentiate `exp (XcoordL (L_a u)) = mulA (exp (XcoordL u))` at `y`!
      have hev_eq : (fun u => NormedSpace.exp (XcoordL (L_a u))) =ᶠ[𝓝 y]
          (fun u => mulA (NormedSpace.exp (XcoordL u))) := by
        filter_upwards [hDa_open.mem_nhds hy] with u hu
        have h1 : expMap (L_a u) = a * expMap u := by
          dsimp only [L_a]; rw [← hψ_eq_on hu.2]; exact hleft_inv _ hu.2
        show (NormedSpace.exp (XcoordL (L_a u))).val = (mulA (NormedSpace.exp (XcoordL u))).val
        rw [LMatH_exp_val]
        change NormedSpace.exp (Xcoord (L_a u)) = _
        rw [← hexpMap_spec (L_a u), h1, map_mul, hexpMap_spec u]
        change _ = (LMatH.mk (M.ρ a) * NormedSpace.exp (XcoordL u)).val
        rw [LMatH_mul_val, LMatH_mk_val, LMatH_exp_val]; rfl
      have hLHS_deriv : HasFDerivAt (fun u => NormedSpace.exp (XcoordL (L_a u)))
          ((fderiv ℝ (NormedSpace.exp : LMatH M.repDim → LMatH M.repDim) (XcoordL z)).comp
            (XcoordL.comp (fderiv ℝ L_a y))) y := by
        have hinner : HasFDerivAt (fun u => XcoordL (L_a u)) (XcoordL.comp (fderiv ℝ L_a y)) y :=
          XcoordL.hasFDerivAt.comp y hLa_hasFDeriv
        have houter : HasFDerivAt (NormedSpace.exp : LMatH M.repDim → LMatH M.repDim)
            (fderiv ℝ (NormedSpace.exp : LMatH M.repDim → LMatH M.repDim) (XcoordL z))
            (XcoordL (L_a y)) := LMatH_hasStrictFDerivAt_exp (XcoordL z) |>.hasFDerivAt
        exact houter.comp y hinner
      have hderiv_eq : (fderiv ℝ (NormedSpace.exp : LMatH M.repDim → LMatH M.repDim) (XcoordL z)).comp
          (XcoordL.comp (fderiv ℝ L_a y)) =
          mulA.comp ((fderiv ℝ (NormedSpace.exp : LMatH M.repDim → LMatH M.repDim) (XcoordL y)).comp XcoordL) :=
        hLHS_deriv.unique (hmul_exp_deriv.congr_of_eventuallyEq hev_eq)
      -- Apply Duhamel on both sides and cancel `exp (XcoordL z)`!
      let By := dexpBasisMat T (Xcoord y) 1
      let Bz := dexpBasisMat T (Xcoord z) 1
      have hlin_eq : (Matrix.toLin' Bz).comp (fderiv ℝ L_a y).toLinearMap = Matrix.toLin' By := by
        apply LinearMap.ext
        intro v
        have hv := congrArg (fun f : (Fin M.dim → ℝ) →L[ℝ] LMatH M.repDim => f v) hderiv_eq
        change fderiv ℝ (NormedSpace.exp : LMatH M.repDim → LMatH M.repDim)
            (XcoordL z) (XcoordL (fderiv ℝ L_a y v)) =
          mulA (fderiv ℝ (NormedSpace.exp : LMatH M.repDim → LMatH M.repDim) (XcoordL y) (XcoordL v)) at hv
        have hdu_z : fderiv ℝ (NormedSpace.exp : LMatH M.repDim → LMatH M.repDim)
              (XcoordL z) (XcoordL (fderiv ℝ L_a y v)) =
            NormedSpace.exp (XcoordL z) * XcoordL (Bz.mulVec (fderiv ℝ L_a y v)) :=
          dexpBasisMat_apply_coord M T horth hclosed z (fderiv ℝ L_a y v)
        have hdu_y : fderiv ℝ (NormedSpace.exp : LMatH M.repDim → LMatH M.repDim)
              (XcoordL y) (XcoordL v) =
            NormedSpace.exp (XcoordL y) * XcoordL (By.mulVec v) :=
          dexpBasisMat_apply_coord M T horth hclosed y v
        rw [hdu_z, hdu_y] at hv
        have hmul_assoc : mulA (NormedSpace.exp (XcoordL y) * XcoordL (By.mulVec v)) =
            NormedSpace.exp (XcoordL z) * XcoordL (By.mulVec v) := by
          change LMatH.mk (M.ρ a) * (NormedSpace.exp (XcoordL y) * XcoordL (By.mulVec v)) =
            NormedSpace.exp (XcoordL z) * XcoordL (By.mulVec v)
          rw [← mul_assoc]
          congr 1
        rw [hmul_assoc] at hv
        have hinv : NormedSpace.exp (-(XcoordL z)) * NormedSpace.exp (XcoordL z) = 1 := by
          rw [← LMatH_exp_mul_commute (Commute.neg_left (Commute.refl _)), neg_add_cancel,
            NormedSpace.exp_zero]
        have hcancel := congrArg (fun M' : LMatH M.repDim => NormedSpace.exp (-(XcoordL z)) * M') hv
        rw [← mul_assoc, hinv, one_mul, ← mul_assoc, hinv, one_mul] at hcancel
        have hcoord_eq := congrArg coordL hcancel
        rw [hcoord_Xcoord, hcoord_Xcoord] at hcoord_eq
        exact hcoord_eq
      have hdet_eq : Bz.det * (fderiv ℝ L_a y).det = By.det := by
        have h := congrArg LinearMap.det hlin_eq
        rw [LinearMap.det_comp, LinearMap.det_toLin', LinearMap.det_toLin'] at h
        exact h
      have hBy_pos : 0 < By.det := hρ_pos y hy.1
      have hBz_pos : 0 < Bz.det := hρ_pos z hz_ball
      have hfderiv_pos : 0 < (fderiv ℝ L_a y).det := by nlinarith
      refine ⟨hLa_hasFDeriv.hasFDerivWithinAt, ?_⟩
      rw [abs_of_pos hfderiv_pos, mul_comm]
      exact hdet_eq
    -- Now compute both sides using `lintegral_map` and `lintegral_image_eq_lintegral_abs_det_fderiv_mul`.
    dsimp only [μ_loc]
    rw [MeasureTheory.lintegral_map hF_meas hexpMap_cont.measurable,
      MeasureTheory.lintegral_map (f := fun z => F (a⁻¹ * z))
        (hF_meas.comp (measurable_const_mul a⁻¹)) hexpMap_cont.measurable]
    dsimp only [ν]
    have hρ_meas : Measurable (fun y => ENNReal.ofReal (ρ_nn y)) :=
      ENNReal.continuous_ofReal.measurable.comp hρ_nn_cont.measurable
    rw [lintegral_withDensity_eq_lintegral_mul _ hρ_meas
        (show Measurable (fun y => F (expMap y)) from hF_meas.comp hexpMap_cont.measurable),
      lintegral_withDensity_eq_lintegral_mul _ hρ_meas
        (show Measurable (fun z => F (a⁻¹ * expMap z)) from
          (hF_meas.comp (measurable_const_mul a⁻¹)).comp hexpMap_cont.measurable)]
    -- Restrict left side to `D_a` and right side to `D_ainv`.
    have hLHS_rest : ∫⁻ y in Metric.ball (0 : Fin M.dim → ℝ) r₀,
          ENNReal.ofReal (ρ_nn y) * F (expMap y) ∂volume =
        ∫⁻ y in D_a, ENNReal.ofReal (ρ_nn y) * F (expMap y) ∂volume := by
      rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
        ← lintegral_indicator hDa_open.measurableSet]
      refine lintegral_congr fun y => ?_
      by_cases hy1 : y ∈ Metric.ball 0 r₀
      · by_cases hy2 : a * expMap y ∈ W₀
        · simp [Set.indicator_of_mem hy1, Set.indicator_of_mem (show y ∈ D_a from ⟨hy1, hy2⟩)]
        · have hnot : y ∉ D_a := fun h => hy2 h.2
          simp [Set.indicator_of_mem hy1, Set.indicator_of_notMem hnot, hF_aW₀ (expMap y) hy2]
      · have hnot : y ∉ D_a := fun h => hy1 h.1
        simp [Set.indicator_of_notMem hy1, Set.indicator_of_notMem hnot]
    have hRHS_rest : ∫⁻ z in Metric.ball (0 : Fin M.dim → ℝ) r₀,
          ENNReal.ofReal (ρ_nn z) * F (a⁻¹ * expMap z) ∂volume =
        ∫⁻ z in D_ainv, ENNReal.ofReal (ρ_nn z) * F (a⁻¹ * expMap z) ∂volume := by
      have hDainv_meas : MeasurableSet D_ainv :=
        Metric.isOpen_ball.measurableSet.inter
          (hW₀_open.preimage (continuous_const.mul hexpMap_cont)).measurableSet
      rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
        ← lintegral_indicator hDainv_meas]
      refine lintegral_congr fun z => ?_
      by_cases hz1 : z ∈ Metric.ball 0 r₀
      · by_cases hz2 : a⁻¹ * expMap z ∈ W₀
        · simp [Set.indicator_of_mem hz1, Set.indicator_of_mem (show z ∈ D_ainv from ⟨hz1, hz2⟩)]
        · have hnot : z ∉ D_ainv := fun h => hz2 h.2
          simp [Set.indicator_of_mem hz1, Set.indicator_of_notMem hnot, hF_W₀ (a⁻¹ * expMap z) hz2]
      · have hnot : z ∉ D_ainv := fun h => hz1 h.1
        simp [Set.indicator_of_notMem hz1, Set.indicator_of_notMem hnot]
    simp only [Pi.mul_apply]
    rw [hLHS_rest, hRHS_rest, ← hLa_img]
    rw [MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      hDa_open.measurableSet (fun y hy => (hLa_deriv y hy).1) hLa_inj]
    refine setLIntegral_congr_fun hDa_open.measurableSet fun y hy => ?_
    have hz_ball : L_a y ∈ Metric.ball 0 r₀ := (hLa_maps hy).1
    have hexp_La : expMap (L_a y) = a * expMap y := by
      dsimp only [L_a]; rw [← hψ_eq_on hy.2]; exact hleft_inv _ hy.2
    rw [hexp_La, inv_mul_cancel_left, hρ_nn_eq y hy.1, hρ_nn_eq (L_a y) hz_ball,
      ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), (hLa_deriv y hy).2]
  -- Step 8: Fubini uniqueness: `M.haarProb.restrict W₀ = ENNReal.ofReal c₀ • μ_loc`.
  have hfubini : ∀ (A : Set M.G), MeasurableSet A → A ⊆ W₀ →
      μ_loc A * M.haarProb W₀ = μ_loc W₀ * M.haarProb A :=
    fun A hA_meas hA_sub =>
      haarProb_fubini_local_left_inv M W₀ hW₀_open μ_loc hμ_loc_left_inv A hA_meas hA_sub
  -- Step 9: Positivity & finiteness of `M.haarProb W₀` and `μ_loc W₀`, define `c₀ > 0`.
  have hHaar_pos : 0 < M.haarProb W₀ := hW₀_open.measure_pos M.haarProb ⟨1, h1_W₀⟩
  have hHaar_lt_top : M.haarProb W₀ < ⊤ := measure_lt_top M.haarProb W₀
  have hμ_loc_W₀_eq : μ_loc W₀ = ν (Metric.ball (0 : Fin M.dim → ℝ) r₀) := by
    dsimp only [μ_loc]
    rw [Measure.map_apply hexpMap_cont.measurable hW₀_open.measurableSet]
    dsimp only [ν]
    rw [withDensity_apply _ (hW₀_open.measurableSet.preimage hexpMap_cont.measurable),
      withDensity_apply _ Metric.isOpen_ball.measurableSet,
      Measure.restrict_restrict (hW₀_open.measurableSet.preimage hexpMap_cont.measurable),
      Measure.restrict_restrict Metric.isOpen_ball.measurableSet, Set.inter_self]
    have hinter : expMap ⁻¹' W₀ ∩ Metric.ball (0 : Fin M.dim → ℝ) r₀ = Metric.ball 0 r₀ :=
      Set.inter_eq_right.mpr hmaps_exp
    rw [hinter]
  have hμ_loc_pos : 0 < μ_loc W₀ := by
    rw [hμ_loc_W₀_eq]
    dsimp only [ν]
    rw [withDensity_apply _ Metric.isOpen_ball.measurableSet,
      Measure.restrict_restrict Metric.isOpen_ball.measurableSet, Set.inter_self]
    have hlow : ENNReal.ofReal (1 / 2 : ℝ) * volume (Metric.ball (0 : Fin M.dim → ℝ) r₀) ≤
        ∫⁻ y in Metric.ball (0 : Fin M.dim → ℝ) r₀, ENNReal.ofReal (ρ_nn y) ∂volume := by
      calc ENNReal.ofReal (1 / 2 : ℝ) * volume (Metric.ball (0 : Fin M.dim → ℝ) r₀)
          = ∫⁻ _y in Metric.ball (0 : Fin M.dim → ℝ) r₀, ENNReal.ofReal (1 / 2 : ℝ) ∂volume := by simp
        _ ≤ ∫⁻ y in Metric.ball (0 : Fin M.dim → ℝ) r₀, ENNReal.ofReal (ρ_nn y) ∂volume := by
            refine setLIntegral_mono_ae (by fun_prop) (Filter.Eventually.of_forall fun y hy => ?_)
            rw [hρ_nn_eq y hy]
            have h := (hr₀_sub (Metric.ball_subset_closedBall hy)).2
            rw [Set.mem_preimage, Set.mem_Ioi] at h
            exact ENNReal.ofReal_le_ofReal h.le
    have hball_pos : 0 < volume (Metric.ball (0 : Fin M.dim → ℝ) r₀) :=
      Metric.measure_ball_pos volume 0 hr₀_pos
    have hprod_pos : 0 < ENNReal.ofReal (1 / 2 : ℝ) * volume (Metric.ball (0 : Fin M.dim → ℝ) r₀) :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hball_pos.ne'
    exact lt_of_lt_of_le hprod_pos hlow
  have hμ_loc_lt_top : μ_loc W₀ < ⊤ := measure_lt_top μ_loc W₀
  let c₀ : ℝ := (M.haarProb W₀).toReal / (μ_loc W₀).toReal
  have hc₀_pos : 0 < c₀ :=
    div_pos (ENNReal.toReal_pos hHaar_pos.ne' hHaar_lt_top.ne)
      (ENNReal.toReal_pos hμ_loc_pos.ne' hμ_loc_lt_top.ne)
  have hhaar_eq_smul : M.haarProb.restrict W₀ = ENNReal.ofReal c₀ • μ_loc := by
    ext S hS
    rw [Measure.restrict_apply hS, Measure.smul_apply, smul_eq_mul]
    have hSW : S ∩ W₀ ⊆ W₀ := Set.inter_subset_right
    have hfub := hfubini (S ∩ W₀) (hS.inter hW₀_open.measurableSet) hSW
    have hμ_inter : μ_loc (S ∩ W₀) = μ_loc S := by
      dsimp only [μ_loc]
      rw [Measure.map_apply hexpMap_cont.measurable (hS.inter hW₀_open.measurableSet),
        Measure.map_apply hexpMap_cont.measurable hS]
      dsimp only [ν]
      rw [withDensity_apply _ ((hS.inter hW₀_open.measurableSet).preimage hexpMap_cont.measurable),
        withDensity_apply _ (hS.preimage hexpMap_cont.measurable),
        Measure.restrict_restrict ((hS.inter hW₀_open.measurableSet).preimage hexpMap_cont.measurable),
        Measure.restrict_restrict (hS.preimage hexpMap_cont.measurable)]
      have heq_set : (expMap ⁻¹' (S ∩ W₀)) ∩ Metric.ball 0 r₀ = (expMap ⁻¹' S) ∩ Metric.ball 0 r₀ := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_preimage]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, hmaps_exp h3⟩, h3⟩⟩
      rw [heq_set]
    rw [hμ_inter] at hfub
    have hc₀_enn : ENNReal.ofReal c₀ = M.haarProb W₀ / μ_loc W₀ := by
      dsimp only [c₀]
      rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hμ_loc_pos.ne' hμ_loc_lt_top.ne),
        ENNReal.ofReal_toReal hHaar_lt_top.ne, ENNReal.ofReal_toReal hμ_loc_lt_top.ne]
    rw [hc₀_enn, ENNReal.div_eq_inv_mul, mul_assoc, mul_comm (M.haarProb W₀) (μ_loc S),
      ← mul_assoc]
    have hcancel : μ_loc W₀ * M.haarProb (S ∩ W₀) = M.haarProb W₀ * μ_loc S := by
      rw [mul_comm (M.haarProb W₀) (μ_loc S)]; exact hfub.symm
    have hmul := congrArg (fun x => (μ_loc W₀)⁻¹ * x) hcancel
    simp only [← mul_assoc, ENNReal.inv_mul_cancel hμ_loc_pos.ne' hμ_loc_lt_top.ne, one_mul] at hmul
    rw [hmul, mul_assoc, mul_comm (M.haarProb W₀) (μ_loc S), ← mul_assoc]
  -- Step 10: Push forward by `ψ`!
  have hmap_eq : Measure.map ψ (M.haarProb.restrict W₀) =
      (volume.restrict (Metric.ball (0 : Fin M.dim → ℝ) r₀)).withDensity
        (fun y => ENNReal.ofReal (c₀ * ρ_nn y)) := by
    rw [hhaar_eq_smul, Measure.map_smul _ hψ_meas.aemeasurable]
    have hmap_μ : Measure.map ψ μ_loc = ν := by
      dsimp only [μ_loc]
      rw [Measure.map_map hψ_meas hexpMap_cont.measurable]
      ext T_set hT_meas
      rw [Measure.map_apply (hψ_meas.comp hexpMap_cont.measurable) hT_meas]
      dsimp only [ν]
      rw [withDensity_apply _ ((hψ_meas.comp hexpMap_cont.measurable) hT_meas),
        withDensity_apply _ hT_meas,
        Measure.restrict_restrict ((hψ_meas.comp hexpMap_cont.measurable) hT_meas),
        Measure.restrict_restrict hT_meas]
      have heq_set : (ψ ∘ expMap) ⁻¹' T_set ∩ Metric.ball 0 r₀ = T_set ∩ Metric.ball 0 r₀ := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply]
        exact ⟨fun ⟨h1, h2⟩ => ⟨by rwa [hright_inv y h2] at h1, h2⟩,
          fun ⟨h1, h2⟩ => ⟨by rwa [hright_inv y h2], h2⟩⟩
      rw [heq_set]
    rw [hmap_μ]
    ext T_set hT_meas
    rw [Measure.smul_apply, smul_eq_mul,
      withDensity_apply _ hT_meas, withDensity_apply _ hT_meas,
      ← lintegral_const_mul (ENNReal.ofReal c₀)
        (show Measurable (fun y => ENNReal.ofReal (ρ_nn y)) from
          ENNReal.continuous_ofReal.measurable.comp hρ_nn_cont.measurable)]
    refine lintegral_congr fun y => ?_
    rw [ENNReal.ofReal_mul hc₀_pos.le]
  exact ⟨r₀, hr₀_pos, W₀, hW₀_open, h1_W₀, ψ, expMap, c₀, hc₀_pos,
    hψ_meas, hψ_contOn, hexpMap_cont, hψ_one, hexpMap_zero, hexpMap_spec,
    hmaps_ψ, hmaps_exp, hleft_inv, hright_inv, hρ_pos, hmap_eq⟩

end PCMMassGap
