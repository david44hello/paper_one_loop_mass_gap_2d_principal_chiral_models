-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SimpleModelBasis
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Proofs.GroupObservationKernel
public import PCMMassGap.Proofs.TorusBlockKernels
public import PCMMassGap.Proofs.AncestralBlockKernels
public import PCMMassGap.Proofs.TorusEdgeFactorization
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Compactness.Compact

/-!
# General-Model Centered-Weight Measurable Group Observation Kernel (§3, §5.1, §5.3)

Extends `GroupObservationKernel.lean` + `SU2ObsWitness.lean` from `SU(2)` at `L = 2` to EVERY
eligible simple non-Abelian compact Lie group model `(M : PCMGroupRep)` (`IsSimpleNonAbelianModel M`)
and EVERY block size `L ≥ 2` (in particular every dyadic `L = 2^q ≥ 2`):
1. **Centered Parabolic Vanishing-First-Moment Bump Witness:**
   `centeredBumpWeight L : Fin L × Fin L → ℝ` (an explicit parabolic witness; the compactly
   supported `C^∞` `L/5` bump of `SharpO4 §4 p. 34` is constructed in `GroupBlockGeometry30B`)
   satisfies `0 ≤ b_wt`, `∑ b_wt = 1`, `b_wt p ≤ (9 / 4) / L²`, exact reflection symmetry under
   `Fin.rev` in both coordinates, and exact vanishing first moment
   `∑_p b_wt p * (p_i - (L - 1) / 2) = 0` in both directions.
2. **General Compact Lie Group Tubular Nearest-Point Projection (`δ > 0`, `proj`):**
   Proves directly in Lean (with zero extra axioms):
   - Lie–Trotter exponential closure `∀ X ∈ 𝔤, ∃ g : M.G, M.ρ g = exp X`,
   - Cartan local exponential chart via the Inverse Function Theorem on
     `F(A) = exp(π_𝔤 A) * exp(π_{𝔤^⊥} A) * exp(π_herm A)` and closedness of `ρ(G)`,
   - Strong convexity of `t ↦ ‖B - exp(t X)‖_HS²` along 1-parameter subgroups, yielding a
     uniform tube radius `δ > 0` with unique nearest-point projection `proj` on the open tube
     `{A | ∃ g, ‖A - ρ(g)‖_HS² < δ²}` (fallback `1` outside),
   - Continuity of `proj` on the open tube via compact filter cluster points, yielding exact
     Borel measurability `Measurable (fun cfg => spec.proj (blockMatrixMean M spec cfg))`.
3. **Concrete Wiring to `TorusEdgeFactorization` & `AncestralBlockKernels`:**
   Exports `generalOneStepTorusObsKernel`, `generalAncestralBlockKernel`, exact
   `G_eff`-equivariance, and exact `general_iterated_block_edge_marginal` matching
   `BlockClosureExternalInputs` for every eligible `M` and `L ≥ 2`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology Matrix.Norms.Operator
open MeasureTheory ProbabilityTheory Filter

/-! ### 1. Centered Parabolic Vanishing-First-Moment Bump Witness -/

/-- Unnormalized 1D symmetric parabolic bump `raw(i) = (i + 1) * (L - i)` on `Fin L`. -/
noncomputable def centeredBumpRaw1D (L : ℕ) (i : Fin L) : ℝ :=
  ((i.val + 1 : ℕ) : ℝ) * ((L - i.val : ℕ) : ℝ)

/-- Total 1D bump weight `Z₁(L) = ∑_{i : Fin L} (i + 1) * (L - i)`. -/
noncomputable def centeredBumpZ1D (L : ℕ) : ℝ :=
  ∑ i : Fin L, centeredBumpRaw1D L i

/-- Normalized 1D centered bump weight on `Fin L`. -/
noncomputable def centeredBumpWeight1D (L : ℕ) (i : Fin L) : ℝ :=
  centeredBumpRaw1D L i / centeredBumpZ1D L

/-- Normalized 2D product centered parabolic bump weight on `Fin L × Fin L` (parabolic witness). -/
noncomputable def centeredBumpWeight (L : ℕ) (p : Fin L × Fin L) : ℝ :=
  centeredBumpWeight1D L p.1 * centeredBumpWeight1D L p.2

private lemma centeredBumpRaw1D_pos (L : ℕ) (i : Fin L) : 0 < centeredBumpRaw1D L i := by
  unfold centeredBumpRaw1D
  have h1 : 0 < i.val + 1 := Nat.succ_pos _
  have h2 : 0 < L - i.val := Nat.sub_pos_of_lt i.isLt
  positivity

private lemma centeredBumpRaw1D_rev (L : ℕ) (i : Fin L) :
    centeredBumpRaw1D L (Fin.rev i) = centeredBumpRaw1D L i := by
  unfold centeredBumpRaw1D
  have hrev : (Fin.rev i).val = L - (i.val + 1) := Fin.val_rev i
  have hlt : i.val < L := i.isLt
  have h1 : (Fin.rev i).val + 1 = L - i.val := by omega
  have h2 : L - (Fin.rev i).val = i.val + 1 := by omega
  rw [h1, h2, mul_comm]

private lemma centeredBumpZ1D_formula (L : ℕ) :
    6 * centeredBumpZ1D L = (L : ℝ) * ((L : ℝ) + 1) * ((L : ℝ) + 2) := by
  induction L with
  | zero => simp [centeredBumpZ1D]
  | succ n ih =>
    unfold centeredBumpZ1D at ih ⊢
    rw [Fin.sum_univ_castSucc]
    have hlast : centeredBumpRaw1D (n + 1) (Fin.last n) = (n : ℝ) + 1 := by
      unfold centeredBumpRaw1D
      simp only [Fin.val_last, Nat.add_sub_cancel_left, Nat.cast_add, Nat.cast_one, mul_one]
    have hstep : ∀ i : Fin n,
        centeredBumpRaw1D (n + 1) i.castSucc =
          centeredBumpRaw1D n i + ((i.val + 1 : ℕ) : ℝ) := by
      intro i
      unfold centeredBumpRaw1D
      simp only [Fin.val_castSucc]
      have hsub : n + 1 - i.val = (n - i.val) + 1 := by omega
      rw [hsub]
      push_cast
      ring
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, hlast]
    have htri : 2 * ∑ i : Fin n, ((i.val + 1 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := by
      clear ih hlast hstep
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        push_cast at ihm ⊢
        linarith
    push_cast at htri ⊢
    linarith

private lemma centeredBumpZ1D_pos {L : ℕ} (hL : 1 ≤ L) : 0 < centeredBumpZ1D L := by
  have h := centeredBumpZ1D_formula L
  have hL' : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hpos : 0 < (L : ℝ) * ((L : ℝ) + 1) * ((L : ℝ) + 2) := by positivity
  linarith

public lemma centeredBumpWeight1D_nonneg (L : ℕ) (i : Fin L) :
    0 ≤ centeredBumpWeight1D L i := by
  unfold centeredBumpWeight1D
  have hL : 1 ≤ L := by have := i.isLt; omega
  exact div_nonneg (centeredBumpRaw1D_pos L i).le (centeredBumpZ1D_pos hL).le

public lemma centeredBumpWeight1D_sum {L : ℕ} (hL : 1 ≤ L) :
    ∑ i : Fin L, centeredBumpWeight1D L i = 1 := by
  unfold centeredBumpWeight1D
  rw [← Finset.sum_div]
  exact div_self (centeredBumpZ1D_pos hL).ne'

public lemma centeredBumpWeight1D_upper {L : ℕ} (hL : 1 ≤ L) (i : Fin L) :
    centeredBumpWeight1D L i ≤ (3 / 2 : ℝ) / (L : ℝ) := by
  unfold centeredBumpWeight1D
  have hZpos : 0 < centeredBumpZ1D L := centeredBumpZ1D_pos hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  rw [div_le_div_iff₀ hZpos hLpos]
  have hZ := centeredBumpZ1D_formula L
  have hraw : 4 * centeredBumpRaw1D L i ≤ ((L : ℝ) + 1) ^ 2 := by
    unfold centeredBumpRaw1D
    have hsum : ((i.val + 1 : ℕ) : ℝ) + ((L - i.val : ℕ) : ℝ) = (L : ℝ) + 1 := by
      have hi : i.val ≤ L := le_of_lt i.isLt
      have hcast : ((L - i.val : ℕ) : ℝ) = (L : ℝ) - (i.val : ℝ) := Nat.cast_sub hi
      rw [hcast]; push_cast; ring
    nlinarith [sq_nonneg (((i.val + 1 : ℕ) : ℝ) - ((L - i.val : ℕ) : ℝ))]
  nlinarith

public lemma centeredBumpWeight1D_rev (L : ℕ) (i : Fin L) :
    centeredBumpWeight1D L (Fin.rev i) = centeredBumpWeight1D L i := by
  unfold centeredBumpWeight1D
  rw [centeredBumpRaw1D_rev]

public lemma centeredBumpWeight1D_first_moment (L : ℕ) :
    ∑ i : Fin L, centeredBumpWeight1D L i * ((i.val : ℝ) - ((L : ℝ) - 1) / 2) = 0 := by
  have hsum_rev :
      ∑ i : Fin L, centeredBumpWeight1D L (Fin.rev i) *
        (((Fin.rev i).val : ℝ) - ((L : ℝ) - 1) / 2) =
      ∑ i : Fin L, centeredBumpWeight1D L i * ((i.val : ℝ) - ((L : ℝ) - 1) / 2) :=
    Equiv.sum_comp Fin.revPerm
      (fun i : Fin L => centeredBumpWeight1D L i * ((i.val : ℝ) - ((L : ℝ) - 1) / 2))
  have hneg : ∀ i : Fin L,
      centeredBumpWeight1D L (Fin.rev i) * (((Fin.rev i).val : ℝ) - ((L : ℝ) - 1) / 2) =
      -(centeredBumpWeight1D L i * ((i.val : ℝ) - ((L : ℝ) - 1) / 2)) := by
    intro i
    rw [centeredBumpWeight1D_rev]
    have hval : ((Fin.rev i).val : ℝ) = (L : ℝ) - 1 - (i.val : ℝ) := by
      rw [Fin.val_rev]
      have h1 : i.val + 1 ≤ L := i.isLt
      rw [Nat.cast_sub h1, Nat.cast_add, Nat.cast_one]
      ring
    rw [hval]
    ring
  simp_rw [hneg] at hsum_rev
  rw [Finset.sum_neg_distrib] at hsum_rev
  linarith

public lemma centeredBumpWeight_nonneg (L : ℕ) (p : Fin L × Fin L) :
    0 ≤ centeredBumpWeight L p :=
  mul_nonneg (centeredBumpWeight1D_nonneg L p.1) (centeredBumpWeight1D_nonneg L p.2)

public lemma centeredBumpWeight_sum {L : ℕ} (hL : 1 ≤ L) :
    ∑ p : Fin L × Fin L, centeredBumpWeight L p = 1 := by
  unfold centeredBumpWeight
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [centeredBumpWeight1D_sum hL]
  simp only [mul_one, centeredBumpWeight1D_sum hL]

public lemma centeredBumpWeight_upper {L : ℕ} (hL : 1 ≤ L) (p : Fin L × Fin L) :
    centeredBumpWeight L p ≤ (9 / 4 : ℝ) / (L : ℝ) ^ 2 := by
  unfold centeredBumpWeight
  have h1 := centeredBumpWeight1D_upper hL p.1
  have h2 := centeredBumpWeight1D_upper hL p.2
  have hm := mul_le_mul h1 h2 (centeredBumpWeight1D_nonneg L p.2) (by positivity)
  have hrew : (3 / 2 : ℝ) / (L : ℝ) * ((3 / 2 : ℝ) / (L : ℝ)) = (9 / 4 : ℝ) / (L : ℝ) ^ 2 := by
    ring
  linarith

public lemma centeredBumpWeight_symm_fst (L : ℕ) (p : Fin L × Fin L) :
    centeredBumpWeight L (Fin.rev p.1, p.2) = centeredBumpWeight L p := by
  unfold centeredBumpWeight
  rw [centeredBumpWeight1D_rev]

public lemma centeredBumpWeight_symm_snd (L : ℕ) (p : Fin L × Fin L) :
    centeredBumpWeight L (p.1, Fin.rev p.2) = centeredBumpWeight L p := by
  unfold centeredBumpWeight
  rw [centeredBumpWeight1D_rev]

/-- Vanishing first moment in the first coordinate (`SharpO4 §4 p. 34`). -/
public lemma centeredBumpWeight_first_moment_fst (L : ℕ) :
    ∑ p : Fin L × Fin L, centeredBumpWeight L p * ((p.1.val : ℝ) - ((L : ℝ) - 1) / 2) = 0 := by
  unfold centeredBumpWeight
  rw [Fintype.sum_prod_type]
  have hrew : ∀ i : Fin L,
      ∑ j : Fin L, centeredBumpWeight1D L i * centeredBumpWeight1D L j *
        ((i.val : ℝ) - ((L : ℝ) - 1) / 2) =
      (centeredBumpWeight1D L i * ((i.val : ℝ) - ((L : ℝ) - 1) / 2)) *
        ∑ j : Fin L, centeredBumpWeight1D L j := by
    intro i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hrew]
  rw [← Finset.sum_mul, centeredBumpWeight1D_first_moment, zero_mul]

/-- Vanishing first moment in the second coordinate (`SharpO4 §4 p. 34`). -/
public lemma centeredBumpWeight_first_moment_snd (L : ℕ) :
    ∑ p : Fin L × Fin L, centeredBumpWeight L p * ((p.2.val : ℝ) - ((L : ℝ) - 1) / 2) = 0 := by
  unfold centeredBumpWeight
  rw [Fintype.sum_prod_type]
  have hrew : ∀ i : Fin L,
      ∑ j : Fin L, centeredBumpWeight1D L i * centeredBumpWeight1D L j *
        ((j.val : ℝ) - ((L : ℝ) - 1) / 2) =
      centeredBumpWeight1D L i *
        ∑ j : Fin L, centeredBumpWeight1D L j * ((j.val : ℝ) - ((L : ℝ) - 1) / 2) := by
    intro i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hrew]
  simp only [centeredBumpWeight1D_first_moment, mul_zero, Finset.sum_const_zero]

/-! ### 2. Frobenius Norm Helpers & Lie–Trotter Exponential Closure on `𝔤` -/

private lemma frobNormSq_nonneg_go {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ frobNormSq A := by
  unfold frobNormSq frobInner
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun k _ => ?_
  simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (A k i).re, sq_nonneg (A k i).im]

private lemma frobNormSq_eq_sum_normSq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq A = ∑ i : Fin N, ∑ j : Fin N, ‖A j i‖ ^ 2 := by
  unfold frobNormSq frobInner
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma frobNormSq_eq_zero_iff {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    rw [frobNormSq_eq_sum_normSq] at h
    ext j i
    have hi : ∑ k : Fin N, ‖A k i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        Finset.sum_nonneg fun r _ => sq_nonneg _).mp h i (Finset.mem_univ i)
    have hj : ‖A j i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg _).mp hi j (Finset.mem_univ j)
    have hnorm : ‖A j i‖ = 0 := sq_eq_zero_iff.mp hj
    exact norm_eq_zero.mp hnorm
  · rintro rfl
    unfold frobNormSq frobInner; simp

private lemma frobNormSq_le_linfty_sq_go {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq A ≤ ((N : ℝ) ^ 2) * ‖A‖ ^ 2 := by
  rw [frobNormSq_eq_sum_normSq]
  have hentry : ∀ j i : Fin N, ‖A j i‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    intro j i
    have h1 : ‖A j i‖ ≤ ∑ c : Fin N, ‖A j c‖ :=
      Finset.single_le_sum (fun c _ => norm_nonneg _) (Finset.mem_univ i)
    have h2 : ∑ c : Fin N, ‖A j c‖ ≤ ‖A‖ := by
      rw [Matrix.linfty_opNorm_def]
      have hsup : (∑ c : Fin N, ‖A j c‖₊) ≤
          Finset.univ.sup (fun r : Fin N => ∑ c : Fin N, ‖A r c‖₊) :=
        Finset.le_sup (f := fun r : Fin N => ∑ c : Fin N, ‖A r c‖₊) (Finset.mem_univ j)
      simpa only [NNReal.coe_sum, coe_nnnorm] using NNReal.coe_le_coe.mpr hsup
    exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
  calc ∑ i : Fin N, ∑ j : Fin N, ‖A j i‖ ^ 2
      ≤ ∑ _i : Fin N, ∑ _j : Fin N, ‖A‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry j i
    _ = ((N : ℝ) ^ 2) * ‖A‖ ^ 2 := by simp [Finset.sum_const, Fintype.card_fin]; ring

private lemma linfty_sq_le_frobNormSq_go {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    ‖A‖ ^ 2 ≤ (N : ℝ) * frobNormSq A := by
  rw [frobNormSq_eq_sum_normSq]
  have hrow : ∀ r : Fin N, (∑ c : Fin N, ‖A r c‖) ^ 2 ≤ (N : ℝ) * ∑ c : Fin N, ‖A r c‖ ^ 2 := by
    intro r
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun _ => (1 : ℝ)) (fun c => ‖A r c‖)
    simpa [Fintype.card_fin] using hcs
  have hrow_le : ∀ r : Fin N,
      (∑ c : Fin N, ‖A r c‖) ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, ∑ j : Fin N, ‖A j i‖ ^ 2 := by
    intro r
    have hsub : ∑ c : Fin N, ‖A r c‖ ^ 2 ≤ ∑ i : Fin N, ∑ j : Fin N, ‖A j i‖ ^ 2 := by
      refine Finset.sum_le_sum fun c _ => ?_
      exact Finset.single_le_sum (fun j _ => sq_nonneg ‖A j c‖) (Finset.mem_univ r)
    exact (hrow r).trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg N))
  have hnorm_le : ‖A‖ ≤ Real.sqrt ((N : ℝ) * ∑ i : Fin N, ∑ j : Fin N, ‖A j i‖ ^ 2) := by
    rw [Matrix.linfty_opNorm_def]
    have hnn : 0 ≤ Real.sqrt ((N : ℝ) * ∑ i : Fin N, ∑ j : Fin N, ‖A j i‖ ^ 2) := Real.sqrt_nonneg _
    rw [← NNReal.coe_mk _ hnn, NNReal.coe_le_coe]
    refine Finset.sup_le fun r _ => ?_
    rw [← NNReal.coe_le_coe]
    simp only [NNReal.coe_sum, coe_nnnorm, NNReal.coe_mk]
    exact Real.le_sqrt_of_sq_le (hrow_le r)
  have hsq := pow_le_pow_left₀ (norm_nonneg A) hnorm_le 2
  rwa [Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg N)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _))] at hsq

private lemma frobNormSq_mul_le_go {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (A * B) ≤ frobNormSq A * frobNormSq B := by
  rw [frobNormSq_eq_sum_normSq, frobNormSq_eq_sum_normSq, frobNormSq_eq_sum_normSq]
  have hentry : ∀ j i : Fin N,
      ‖(A * B) j i‖ ^ 2 ≤ (∑ k : Fin N, ‖A j k‖ ^ 2) * (∑ k : Fin N, ‖B k i‖ ^ 2) := by
    intro j i
    rw [Matrix.mul_apply]
    have htri : ‖∑ k : Fin N, A j k * B k i‖ ≤ ∑ k : Fin N, ‖A j k‖ * ‖B k i‖ := by
      calc ‖∑ k : Fin N, A j k * B k i‖
          ≤ ∑ k : Fin N, ‖A j k * B k i‖ := norm_sum_le _ _
        _ = ∑ k : Fin N, ‖A j k‖ * ‖B k i‖ := Finset.sum_congr rfl fun k _ => norm_mul _ _
    have hsq1 : ‖∑ k : Fin N, A j k * B k i‖ ^ 2 ≤ (∑ k : Fin N, ‖A j k‖ * ‖B k i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun k => ‖A j k‖) (fun k => ‖B k i‖)
    exact hsq1.trans hcs
  calc ∑ i : Fin N, ∑ j : Fin N, ‖(A * B) j i‖ ^ 2
      ≤ ∑ i : Fin N, ∑ j : Fin N, (∑ k : Fin N, ‖A j k‖ ^ 2) * (∑ k : Fin N, ‖B k i‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry j i
    _ = (∑ j : Fin N, ∑ k : Fin N, ‖A j k‖ ^ 2) * (∑ i : Fin N, ∑ k : Fin N, ‖B k i‖ ^ 2) := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = (∑ i : Fin N, ∑ j : Fin N, ‖A j i‖ ^ 2) * (∑ i : Fin N, ∑ j : Fin N, ‖B j i‖ ^ 2) := by
        congr 1; exact Finset.sum_comm

private lemma frobInner_abs_le_go {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    |frobInner A B| ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by
  have h1 : |frobInner A B| ≤ ∑ i : Fin N, ∑ j : Fin N, ‖A j i‖ * ‖B j i‖ := by
    unfold frobInner
    rw [Matrix.trace, Complex.re_sum]
    calc |∑ i : Fin N, ((Aᴴ * B).diag i).re|
        ≤ ∑ i : Fin N, |((Aᴴ * B).diag i).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, ‖A j i‖ * ‖B j i‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
          calc |∑ j : Fin N, (Aᴴ i j * B j i).re|
              ≤ ∑ j : Fin N, |(Aᴴ i j * B j i).re| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j : Fin N, ‖A j i‖ * ‖B j i‖ := by
                refine Finset.sum_le_sum fun j _ => ?_
                have ha := Complex.abs_re_le_norm (Aᴴ i j * B j i)
                rw [norm_mul, Matrix.conjTranspose_apply, norm_star] at ha
                exact ha
  have hcs : (∑ i : Fin N, ∑ j : Fin N, ‖A j i‖ * ‖B j i‖) ^ 2 ≤
      frobNormSq A * frobNormSq B := by
    rw [frobNormSq_eq_sum_normSq, frobNormSq_eq_sum_normSq]
    have hprod := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N × Fin N))
      (fun p => ‖A p.2 p.1‖) (fun p => ‖B p.2 p.1‖)
    simpa only [Fintype.sum_prod_type] using hprod
  have hsq : |frobInner A B| ^ 2 ≤ frobNormSq A * frobNormSq B :=
    (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans hcs
  have hsqrt := Real.le_sqrt_of_sq_le hsq
  rwa [Real.sqrt_mul (frobNormSq_nonneg_go A)] at hsqrt

private lemma norm_pow_sub_pow_le {α : Type*} [NormedRing α] (P Q : α) (R : ℝ)
    (h1 : ‖(1 : α)‖ ≤ 1) (hR : 1 ≤ R) (hP : ‖P‖ ≤ R) (hQ : ‖Q‖ ≤ R) :
    ∀ m : ℕ, ‖P ^ m - Q ^ m‖ ≤ (m : ℝ) * R ^ m * ‖P - Q‖
  | 0 => by simp
  | m + 1 => by
    have hsplit : P ^ (m + 1) - Q ^ (m + 1) = (P - Q) * P ^ m + Q * (P ^ m - Q ^ m) := by
      rw [pow_succ', pow_succ']; noncomm_ring
    rw [hsplit]
    have hPm : ‖P ^ m‖ ≤ R ^ m := by
      cases m with
      | zero => simpa using h1
      | succ k => exact (norm_pow_le' P (Nat.succ_pos k)).trans (pow_le_pow_left₀ (norm_nonneg P) hP _)
    have hih := norm_pow_sub_pow_le P Q R h1 hR hP hQ m
    have hRnn : 0 ≤ R := by linarith
    have hRpow : R ^ m ≤ R ^ (m + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg hRnn m]
    have hterm1 : ‖(P - Q) * P ^ m‖ ≤ R ^ (m + 1) * ‖P - Q‖ := by
      calc ‖(P - Q) * P ^ m‖
          ≤ ‖P - Q‖ * ‖P ^ m‖ := norm_mul_le _ _
        _ ≤ ‖P - Q‖ * R ^ m := mul_le_mul_of_nonneg_left hPm (norm_nonneg _)
        _ ≤ ‖P - Q‖ * R ^ (m + 1) := mul_le_mul_of_nonneg_left hRpow (norm_nonneg _)
        _ = R ^ (m + 1) * ‖P - Q‖ := mul_comm _ _
    have hterm2 : ‖Q * (P ^ m - Q ^ m)‖ ≤ (m : ℝ) * R ^ (m + 1) * ‖P - Q‖ := by
      calc ‖Q * (P ^ m - Q ^ m)‖
          ≤ ‖Q‖ * ‖P ^ m - Q ^ m‖ := norm_mul_le _ _
        _ ≤ R * ((m : ℝ) * R ^ m * ‖P - Q‖) := mul_le_mul hQ hih (norm_nonneg _) hRnn
        _ = (m : ℝ) * R ^ (m + 1) * ‖P - Q‖ := by rw [pow_succ]; ring
    have htri := norm_add_le ((P - Q) * P ^ m) (Q * (P ^ m - Q ^ m))
    push_cast
    linarith

private lemma linfty_norm_one_le {N : ℕ} :
    ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def]
  have h1 : (Finset.univ.sup fun r : Fin N =>
      ∑ c : Fin N, ‖(1 : Matrix (Fin N) (Fin N) ℂ) r c‖₊) ≤ 1 := by
    refine Finset.sup_le fun r _ => ?_
    rw [Finset.sum_eq_single r]
    · simp
    · intro c _ hcr; simp [Ne.symm hcr]
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  exact_mod_cast h1

private lemma exp_sub_one_add_bound_go {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    ‖NormedSpace.exp A - (1 + A)‖ ≤ Real.exp ‖A‖ * ‖A‖ ^ 2 := by
  have hsum := congrFun (NormedSpace.exp_eq_tsum ℂ (𝔸 := Matrix (Fin N) (Fin N) ℂ)) A
  have hsumm : Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • A ^ n) :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) A
  have hsplit := hsumm.sum_add_tsum_nat_add 2
  have hpoly : ∑ i ∈ Finset.range 2, ((i.factorial : ℂ)⁻¹) • A ^ i = 1 + A := by
    simp [Finset.sum_range_succ]
  rw [hsum, ← hsplit, hpoly, add_sub_cancel_left]
  have htail_le :
      ‖∑' k : ℕ, (((k + 2).factorial : ℂ)⁻¹) • A ^ (k + 2)‖ ≤
        ∑' k : ℕ, ‖(((k + 2).factorial : ℂ)⁻¹) • A ^ (k + 2)‖ :=
    norm_tsum_le_tsum_norm (hsumm.comp_injective (add_left_injective 2)).norm
  have hterm_le : ∀ k : ℕ,
      ‖(((k + 2).factorial : ℂ)⁻¹) • A ^ (k + 2)‖ ≤
        (‖A‖ ^ k / (k.factorial : ℝ)) * ‖A‖ ^ 2 := by
    intro k
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hpow : ‖A ^ (k + 2)‖ ≤ ‖A‖ ^ (k + 2) := norm_pow_le' A (by omega)
    have hfac : (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hinv_le : (((k + 2).factorial : ℝ))⁻¹ ≤ ((k.factorial : ℝ))⁻¹ :=
      inv_anti₀ hfac_pos hfac
    calc (((k + 2).factorial : ℝ))⁻¹ * ‖A ^ (k + 2)‖
        ≤ ((k.factorial : ℝ))⁻¹ * ‖A‖ ^ (k + 2) :=
          mul_le_mul hinv_le hpow (norm_nonneg _) (inv_nonneg.mpr hfac_pos.le)
      _ = (‖A‖ ^ k / (k.factorial : ℝ)) * ‖A‖ ^ 2 := by
          rw [pow_add]; field_simp [hfac_pos.ne']
  have hsumm_exp : Summable (fun k : ℕ => (‖A‖ ^ k / (k.factorial : ℝ)) * ‖A‖ ^ 2) :=
    (Real.summable_pow_div_factorial ‖A‖).mul_right _
  have htsum_le :=
    Summable.tsum_le_tsum hterm_le (hsumm.comp_injective (add_left_injective 2)).norm hsumm_exp
  have hexp_r : (∑' x : ℕ, ‖A‖ ^ x / (x.factorial : ℝ)) = Real.exp ‖A‖ := by
    rw [Real.exp_eq_exp_ℝ]
    exact (congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) ‖A‖).symm
  rw [tsum_mul_right, hexp_r] at htsum_le
  exact htail_le.trans htsum_le

private lemma exp_sub_one_bound_go {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    ‖NormedSpace.exp A - 1‖ ≤ Real.exp ‖A‖ * ‖A‖ := by
  have hsum := congrFun (NormedSpace.exp_eq_tsum ℂ (𝔸 := Matrix (Fin N) (Fin N) ℂ)) A
  have hsumm : Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • A ^ n) :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) A
  have hsplit := hsumm.sum_add_tsum_nat_add 1
  have hpoly : ∑ i ∈ Finset.range 1, ((i.factorial : ℂ)⁻¹) • A ^ i = 1 := by simp
  rw [hsum, ← hsplit, hpoly, add_sub_cancel_left]
  have htail_le :
      ‖∑' k : ℕ, (((k + 1).factorial : ℂ)⁻¹) • A ^ (k + 1)‖ ≤
        ∑' k : ℕ, ‖(((k + 1).factorial : ℂ)⁻¹) • A ^ (k + 1)‖ :=
    norm_tsum_le_tsum_norm (hsumm.comp_injective (add_left_injective 1)).norm
  have hterm_le : ∀ k : ℕ,
      ‖(((k + 1).factorial : ℂ)⁻¹) • A ^ (k + 1)‖ ≤
        (‖A‖ ^ k / (k.factorial : ℝ)) * ‖A‖ := by
    intro k
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hpow : ‖A ^ (k + 1)‖ ≤ ‖A‖ ^ (k + 1) := norm_pow_le' A (by omega)
    have hfac : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hinv_le : (((k + 1).factorial : ℝ))⁻¹ ≤ ((k.factorial : ℝ))⁻¹ :=
      inv_anti₀ hfac_pos hfac
    calc (((k + 1).factorial : ℝ))⁻¹ * ‖A ^ (k + 1)‖
        ≤ ((k.factorial : ℝ))⁻¹ * ‖A‖ ^ (k + 1) :=
          mul_le_mul hinv_le hpow (norm_nonneg _) (inv_nonneg.mpr hfac_pos.le)
      _ = (‖A‖ ^ k / (k.factorial : ℝ)) * ‖A‖ := by
          rw [pow_succ]; field_simp [hfac_pos.ne']
  have hsumm_exp : Summable (fun k : ℕ => (‖A‖ ^ k / (k.factorial : ℝ)) * ‖A‖) :=
    (Real.summable_pow_div_factorial ‖A‖).mul_right _
  have htsum_le :=
    Summable.tsum_le_tsum hterm_le (hsumm.comp_injective (add_left_injective 1)).norm hsumm_exp
  have hexp_r : (∑' x : ℕ, ‖A‖ ^ x / (x.factorial : ℝ)) = Real.exp ‖A‖ := by
    rw [Real.exp_eq_exp_ℝ]
    exact (congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) ‖A‖).symm
  rw [tsum_mul_right, hexp_r] at htsum_le
  exact htail_le.trans htsum_le

private lemma exp_norm_le_go {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    ‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖ := by
  have hsum := congrFun (NormedSpace.exp_eq_tsum ℂ (𝔸 := Matrix (Fin N) (Fin N) ℂ)) A
  have hsumm : Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • A ^ n) :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) A
  rw [hsum]
  have h1 := norm_tsum_le_tsum_norm hsumm.norm
  have hterm : ∀ k : ℕ, ‖((k.factorial : ℂ)⁻¹) • A ^ k‖ ≤ ‖A‖ ^ k / (k.factorial : ℝ) := by
    intro k
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hpow : ‖A ^ k‖ ≤ ‖A‖ ^ k := by
      cases k with
      | zero => simpa using linfty_norm_one_le (N := N)
      | succ m => exact norm_pow_le' A (Nat.succ_pos m)
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    calc ((k.factorial : ℝ))⁻¹ * ‖A ^ k‖
        ≤ ((k.factorial : ℝ))⁻¹ * ‖A‖ ^ k := mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hfac_pos.le)
      _ = ‖A‖ ^ k / (k.factorial : ℝ) := by ring
  have htsum := Summable.tsum_le_tsum hterm hsumm.norm (Real.summable_pow_div_factorial ‖A‖)
  have hexp_r : (∑' x : ℕ, ‖A‖ ^ x / (x.factorial : ℝ)) = Real.exp ‖A‖ := by
    rw [Real.exp_eq_exp_ℝ]
    exact (congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) ‖A‖).symm
  rw [hexp_r] at htsum
  exact h1.trans htsum

private lemma list_prod_exp_div_approx {N : ℕ} (l : List (Matrix (Fin N) (Fin N) ℂ)) :
    ∃ C ≥ 0, ∀ m : ℕ, 1 ≤ m →
      ‖(l.map (fun A => NormedSpace.exp (((1 / (m : ℝ) : ℝ) : ℂ) • A))).prod -
        (1 + ((1 / (m : ℝ) : ℝ) : ℂ) • l.sum)‖ ≤ C / (m : ℝ) ^ 2 := by
  induction l with
  | nil =>
    refine ⟨0, le_refl 0, fun m _ => ?_⟩
    simp
  | cons A t ih =>
    rcases ih with ⟨Ct, hCt, hih⟩
    let S := t.sum
    let E0 := Real.exp ‖A‖
    refine ⟨E0 * ‖A‖ ^ 2 + (1 + ‖A‖) * Ct + E0 * ‖A‖ ^ 2 * (‖S‖ + Ct) + ‖A‖ * ‖S‖,
      by positivity, fun m hm => ?_⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    let invm : ℂ := ((1 / (m : ℝ) : ℝ) : ℂ)
    let P := NormedSpace.exp (invm • A)
    let Q := (t.map (fun B => NormedSpace.exp (invm • B))).prod
    let R_P := P - (1 + invm • A)
    let R_Q := Q - (1 + invm • S)
    have hsplit : P * Q - (1 + invm • (A + S)) =
        R_P * (1 + invm • S + R_Q) + (1 + invm • A) * R_Q + (invm • A) * (invm • S) := by
      dsimp only [R_P, R_Q]
      rw [smul_add]
      have h1 : (1 + invm • S) + (Q - (1 + invm • S)) = Q := add_sub_cancel _ _
      rw [h1, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
        Matrix.mul_one, Matrix.add_mul, Matrix.one_mul]
      abel
    have hnorm_invm : ∀ B : Matrix (Fin N) (Fin N) ℂ, ‖invm • B‖ = ‖B‖ / (m : ℝ) := by
      intro B
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hm_pos)]
      ring
    have hRP : ‖R_P‖ ≤ E0 * ‖A‖ ^ 2 / (m : ℝ) ^ 2 := by
      have h1 := exp_sub_one_add_bound_go (invm • A)
      rw [hnorm_invm A] at h1
      have hle : ‖A‖ / (m : ℝ) ≤ ‖A‖ := div_le_self (norm_nonneg A) hm_ge1
      have hexp : Real.exp (‖A‖ / (m : ℝ)) ≤ E0 := Real.exp_le_exp.mpr hle
      have hsq : (‖A‖ / (m : ℝ)) ^ 2 = ‖A‖ ^ 2 / (m : ℝ) ^ 2 := div_pow _ _ 2
      rw [hsq] at h1
      calc ‖R_P‖ ≤ Real.exp (‖A‖ / (m : ℝ)) * (‖A‖ ^ 2 / (m : ℝ) ^ 2) := h1
        _ ≤ E0 * (‖A‖ ^ 2 / (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hexp (by positivity)
        _ = E0 * ‖A‖ ^ 2 / (m : ℝ) ^ 2 := by ring
    have hRQ : ‖R_Q‖ ≤ Ct / (m : ℝ) ^ 2 := hih m hm
    have hQbound : ‖1 + invm • S + R_Q‖ ≤ 1 + ‖S‖ + Ct := by
      have h1 := norm_add_le (1 + invm • S) R_Q
      have h2 := norm_add_le (1 : Matrix (Fin N) (Fin N) ℂ) (invm • S)
      have h3 : ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 1 := linfty_norm_one_le
      have h4 : ‖invm • S‖ ≤ ‖S‖ := by rw [hnorm_invm]; exact div_le_self (norm_nonneg S) hm_ge1
      have h5 : ‖R_Q‖ ≤ Ct := hRQ.trans (div_le_self hCt (by nlinarith))
      linarith
    have h1A : ‖1 + invm • A‖ ≤ 1 + ‖A‖ := by
      have h2 := norm_add_le (1 : Matrix (Fin N) (Fin N) ℂ) (invm • A)
      have h3 : ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 1 := linfty_norm_one_le
      have h4 : ‖invm • A‖ ≤ ‖A‖ := by rw [hnorm_invm]; exact div_le_self (norm_nonneg A) hm_ge1
      linarith
    have ht1 : ‖R_P * (1 + invm • S + R_Q)‖ ≤
        (E0 * ‖A‖ ^ 2 * (1 + ‖S‖ + Ct)) / (m : ℝ) ^ 2 := by
      calc ‖R_P * (1 + invm • S + R_Q)‖
          ≤ ‖R_P‖ * ‖1 + invm • S + R_Q‖ := norm_mul_le _ _
        _ ≤ (E0 * ‖A‖ ^ 2 / (m : ℝ) ^ 2) * (1 + ‖S‖ + Ct) :=
            mul_le_mul hRP hQbound (norm_nonneg _) (by positivity)
        _ = (E0 * ‖A‖ ^ 2 * (1 + ‖S‖ + Ct)) / (m : ℝ) ^ 2 := by ring
    have ht2 : ‖(1 + invm • A) * R_Q‖ ≤ ((1 + ‖A‖) * Ct) / (m : ℝ) ^ 2 := by
      calc ‖(1 + invm • A) * R_Q‖
          ≤ ‖1 + invm • A‖ * ‖R_Q‖ := norm_mul_le _ _
        _ ≤ (1 + ‖A‖) * (Ct / (m : ℝ) ^ 2) := mul_le_mul h1A hRQ (norm_nonneg _) (by positivity)
        _ = ((1 + ‖A‖) * Ct) / (m : ℝ) ^ 2 := by ring
    have ht3 : ‖(invm • A) * (invm • S)‖ ≤ (‖A‖ * ‖S‖) / (m : ℝ) ^ 2 := by
      calc ‖(invm • A) * (invm • S)‖
          ≤ ‖invm • A‖ * ‖invm • S‖ := norm_mul_le _ _
        _ = (‖A‖ / (m : ℝ)) * (‖S‖ / (m : ℝ)) := by rw [hnorm_invm, hnorm_invm]
        _ = (‖A‖ * ‖S‖) / (m : ℝ) ^ 2 := by ring
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    change ‖P * Q - (1 + invm • (A + S))‖ ≤ _
    rw [hsplit]
    have htri1 := norm_add_le (R_P * (1 + invm • S + R_Q) + (1 + invm • A) * R_Q)
      ((invm • A) * (invm • S))
    have htri2 := norm_add_le (R_P * (1 + invm • S + R_Q)) ((1 + invm • A) * R_Q)
    have hsum_eq :
        (E0 * ‖A‖ ^ 2 * (1 + ‖S‖ + Ct)) / (m : ℝ) ^ 2 +
        ((1 + ‖A‖) * Ct) / (m : ℝ) ^ 2 +
        (‖A‖ * ‖S‖) / (m : ℝ) ^ 2 =
        (E0 * ‖A‖ ^ 2 + (1 + ‖A‖) * Ct + E0 * ‖A‖ ^ 2 * (‖S‖ + Ct) + ‖A‖ * ‖S‖) / (m : ℝ) ^ 2 := by
      ring
    linarith

/-- Private normed-algebra type alias around `Matrix (Fin N) (Fin N) ℂ` avoiding any
`TopologicalSpace` diamond between `instTopologicalSpaceMatrix` and `Matrix.linftyOpNormedRing`. -/
private def LMat (N : ℕ) : Type := Matrix (Fin N) (Fin N) ℂ

private def LMat.mk {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : LMat N := A
private def LMat.val {N : ℕ} (a : LMat N) : Matrix (Fin N) (Fin N) ℂ := a

private def LMat.equiv (N : ℕ) : LMat N ≃ Matrix (Fin N) (Fin N) ℂ := Equiv.refl _

private noncomputable local instance {N : ℕ} : NormedRing (LMat N) :=
  Matrix.linftyOpNormedRing (n := Fin N) (α := ℂ)

private noncomputable local instance {N : ℕ} : NormedAlgebra ℂ (LMat N) :=
  Matrix.linftyOpNormedAlgebra (n := Fin N) (R := ℂ) (α := ℂ)

private noncomputable local instance {N : ℕ} : NormedAlgebra ℝ (LMat N) :=
  Matrix.linftyOpNormedAlgebra (n := Fin N) (R := ℝ) (α := ℂ)

private noncomputable local instance {N : ℕ} : NormedAlgebra ℚ (LMat N) :=
  Matrix.linftyOpNormedAlgebra (n := Fin N) (R := ℚ) (α := ℂ)

private noncomputable local instance {N : ℕ} : NormedSpace ℂ (LMat N) :=
  NormedAlgebra.toNormedSpace (LMat N)

private noncomputable local instance {N : ℕ} : NormedSpace ℝ (LMat N) :=
  NormedAlgebra.toNormedSpace (LMat N)

private lemma LMat_norm_eq {N : ℕ} (a : LMat N) : ‖a‖ = ‖a.val‖ := rfl
private lemma LMat_add_val {N : ℕ} (a b : LMat N) : (a + b).val = a.val + b.val := rfl
private lemma LMat_sub_val {N : ℕ} (a b : LMat N) : (a - b).val = a.val - b.val := rfl
private lemma LMat_mul_val {N : ℕ} (a b : LMat N) : (a * b).val = a.val * b.val := rfl
private lemma LMat_pow_val {N : ℕ} (a : LMat N) (m : ℕ) : (a ^ m).val = a.val ^ m := rfl
private lemma LMat_mk_val {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : (LMat.mk A).val = A := rfl
private lemma LMat_one_val {N : ℕ} : (1 : LMat N).val = 1 := rfl
private lemma LMat_rsmul_val {N : ℕ} (r : ℝ) (a : LMat N) : (r • a).val = (r : ℂ) • a.val := rfl

private local instance LMat_finiteDimensional {N : ℕ} : FiniteDimensional ℝ (LMat N) := by
  let e : Matrix (Fin N) (Fin N) ℂ ≃ₗ[ℝ] LMat N := LinearEquiv.refl ℝ _
  exact Module.Finite.equiv e

private local instance LMat_completeSpace {N : ℕ} : CompleteSpace (LMat N) :=
  FiniteDimensional.complete ℝ (LMat N)

private lemma LMat_val_continuous (N : ℕ) : Continuous (LMat.val : LMat N → Matrix (Fin N) (Fin N) ℂ) := by
  have hpi : ∀ i j : Fin N, Continuous (fun a : LMat N => a.val i j) := by
    intro i j
    refine Metric.continuous_iff.mpr fun a ε hε => ⟨ε, hε, fun b hb => ?_⟩
    have hdist : ‖b.val - a.val‖ < ε := by
      rw [dist_eq_norm, LMat_norm_eq, LMat_sub_val] at hb; exact hb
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

private lemma LMat_mk_continuous (N : ℕ) : Continuous (LMat.mk : Matrix (Fin N) (Fin N) ℂ → LMat N) := by
  rw [continuous_iff_continuousAt]
  intro A₀
  rw [ContinuousAt, Metric.nhds_basis_ball.tendsto_right_iff]
  intro ε hε
  have hcont_sup : ∀ (s : Finset (Fin N)) (f : Fin N → Matrix (Fin N) (Fin N) ℂ → NNReal),
      (∀ r ∈ s, Continuous (f r)) → Continuous (fun A => s.sup (fun r => f r A)) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sup_empty]; exact continuous_const
    | insert r s hr ih =>
      simp only [Finset.sup_insert]
      exact (hf r (Finset.mem_insert_self r s)).sup
        (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
  have hcont_n : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => ‖A - A₀‖) := by
    have heq : (fun A : Matrix (Fin N) (Fin N) ℂ => ‖A - A₀‖) =
        fun A => ((Finset.univ.sup fun r : Fin N =>
          ∑ c : Fin N, ‖A r c - A₀ r c‖₊ : NNReal) : ℝ) := by
      funext A; rw [Matrix.linfty_opNorm_def]; rfl
    rw [heq]
    refine NNReal.continuous_coe.comp (hcont_sup Finset.univ _ fun r _ => ?_)
    exact continuous_finsetSum _ fun c _ => continuous_nnnorm.comp
      ((show Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => A r c) from
        (continuous_apply c).comp (continuous_apply r)).sub continuous_const)
  have hmem : {A : Matrix (Fin N) (Fin N) ℂ | ‖A - A₀‖ < ε} ∈ 𝓝 A₀ :=
    (isOpen_lt hcont_n continuous_const).mem_nhds (by simpa using hε)
  exact Filter.mem_of_superset hmem fun A hA => by
    change LMat.mk A ∈ Metric.ball (LMat.mk A₀) ε
    rw [Metric.mem_ball, dist_eq_norm, LMat_norm_eq, LMat_sub_val, LMat_mk_val, LMat_mk_val]
    exact hA

private lemma LMat_exp_val {N : ℕ} (a : LMat N) :
    (NormedSpace.exp a).val = NormedSpace.exp a.val := by
  have : CompleteSpace (LMat N) := LMat_completeSpace
  have h1 : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • a ^ n) (NormedSpace.exp a) := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) a).hasSum
  have h2 : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • a.val ^ n) (NormedSpace.exp a.val) := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) a.val).hasSum
  let φ : LMat N →+ Matrix (Fin N) (Fin N) ℂ :=
    { toFun := LMat.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have h1' : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • a.val ^ n) (NormedSpace.exp a).val :=
    h1.map φ (LMat_val_continuous N)
  exact h1'.unique h2

private lemma mat_exp_add_of_commute {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hAB : Commute A B) :
    NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B := by
  have : CompleteSpace (LMat N) := LMat_completeSpace
  have hcomm : Commute (LMat.mk A) (LMat.mk B) := congrArg LMat.mk hAB
  have h := congrArg LMat.val (NormedSpace.exp_add_of_commute hcomm)
  rw [LMat_exp_val, LMat_add_val, LMat_mul_val, LMat_exp_val, LMat_exp_val, LMat_mk_val, LMat_mk_val] at h
  exact h

private lemma mat_exp_nsmul {N : ℕ} (m : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    NormedSpace.exp (m • A) = NormedSpace.exp A ^ m := by
  have : CompleteSpace (LMat N) := LMat_completeSpace
  have h := congrArg LMat.val (NormedSpace.exp_nsmul m (LMat.mk A))
  rw [LMat_exp_val, LMat_pow_val, LMat_exp_val, LMat_mk_val] at h
  exact h

private lemma isClosed_range_rho_linfty (M : PCMGroupRep) :
    IsClosed (Set.range M.ρ) :=
  (isCompact_range M.ρ_continuous).isClosed

/-- Lie–Trotter exponential surjectivity on `𝔤`: for any `M` with orthonormal Lie basis `T`
satisfying `∀ a t, exp(t T a) ∈ range(ρ)`, EVERY `X ∈ span ℝ (range T)` satisfies
`∃ g : M.G, M.ρ g = NormedSpace.exp X`. -/
public theorem lie_exp_mem_range (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a)) :
    ∀ X ∈ Submodule.span ℝ (Set.range T), ∃ g : M.G, M.ρ g = NormedSpace.exp X := by
  have hexpand : ∀ X ∈ Submodule.span ℝ (Set.range T),
      X = ∑ a : Fin M.dim, (frobInner (T a) X : ℂ) • T a := by
    intro X hX
    refine Submodule.span_induction
      (p := fun Z _ => Z = ∑ a : Fin M.dim, (frobInner (T a) Z : ℂ) • T a) ?_ ?_ ?_ ?_ hX
    · rintro _ ⟨b, rfl⟩
      rw [Finset.sum_eq_single b]
      · rw [horth b b]; simp
      · intro a _ hab; rw [horth a b]; simp [hab]
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    · simp [frobInner]
    · intro x y _ _ hx hy
      conv_lhs => rw [hx, hy]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hadd : frobInner (T a) (x + y) = frobInner (T a) x + frobInner (T a) y := by
        unfold frobInner; rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
      rw [hadd, Complex.ofReal_add, add_smul]
    · intro r x _ hx
      have hrx : r • x = (r : ℂ) • x := rfl
      rw [hrx]
      conv_lhs => rw [hx]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsm : frobInner (T a) ((r : ℂ) • x) = r * frobInner (T a) x := by
        unfold frobInner
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [hsm, Complex.ofReal_mul, mul_smul]
  intro X hX
  let c : Fin M.dim → ℝ := fun a => frobInner (T a) X
  let l : List (Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :=
    (List.finRange M.dim).map (fun a => (c a : ℂ) • T a)
  have hl_sum : l.sum = X := by
    dsimp only [l]
    have hsum_fin : ((List.finRange M.dim).map (fun a => (c a : ℂ) • T a)).sum =
        ∑ a : Fin M.dim, (c a : ℂ) • T a := by
      rw [← Fin.sum_univ_def]
    rw [hsum_fin]
    exact (hexpand X hX).symm
  let U : ℕ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun m =>
    (l.map (fun A => NormedSpace.exp (((1 / (m : ℝ) : ℝ) : ℂ) • A))).prod
  have hU_mem : ∀ m : ℕ, 1 ≤ m → (U m) ^ m ∈ Set.range M.ρ := by
    intro m _
    have hlist_mem : ∀ (xs : List (Fin M.dim)),
        (xs.map (fun a => NormedSpace.exp (((c a / (m : ℝ) : ℝ) : ℂ) • T a))).prod ∈ Set.range M.ρ := by
      intro xs
      induction xs with
      | nil => exact ⟨1, by simp⟩
      | cons a xs ih =>
        rcases hexp a (c a / (m : ℝ)) with ⟨ga, hga⟩
        rcases ih with ⟨gxs, hgxs⟩
        refine ⟨ga * gxs, ?_⟩
        simp only [List.map_cons, List.prod_cons, map_mul, hga, hgxs]
    have hU_eq : U m = ((List.finRange M.dim).map
        (fun a => NormedSpace.exp (((c a / (m : ℝ) : ℝ) : ℂ) • T a))).prod := by
      dsimp only [U, l]
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun a _ => ?_
      simp only [Function.comp_apply, smul_smul]
      congr 2
      push_cast; ring
    rcases hU_eq ▸ hlist_mem (List.finRange M.dim) with ⟨g, hg⟩
    exact ⟨g ^ m, by rw [map_pow, hg]⟩
  -- Prove `Tendsto (fun m => (U m) ^ m) atTop (𝓝 (NormedSpace.exp X))` entrywise in `instTopologicalSpaceMatrix`!
  rcases list_prod_exp_div_approx l with ⟨C1, hC1, hU_approx⟩
  let C2 : ℝ := Real.exp ‖X‖ * ‖X‖ ^ 2
  have hC2 : 0 ≤ C2 := by positivity
  let K : ℝ := ‖X‖ + C1 + C2
  have hK : 0 ≤ K := by positivity
  have hnorm_tend : ∀ ε > 0, ∃ N0 : ℕ, ∀ m ≥ N0, ‖U m ^ m - NormedSpace.exp X‖ < ε := by
    intro ε hε
    obtain ⟨N0, hN0⟩ := exists_nat_gt ((C1 + C2) * Real.exp K / ε)
    refine ⟨max 1 N0, fun m hm => ?_⟩
    have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
    have hmN : N0 ≤ m := le_trans (le_max_right _ _) hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    let Q := NormedSpace.exp (((1 / (m : ℝ) : ℝ) : ℂ) • X)
    have hQ_pow : Q ^ m = NormedSpace.exp X := by
      dsimp only [Q]
      rw [← mat_exp_nsmul]
      congr 1
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      have h1 : (m : ℂ) * ((1 / (m : ℝ) : ℝ) : ℂ) = 1 := by
        have hne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm1)
        push_cast; field_simp [hne]
      rw [h1, one_smul]
    have hQ_approx : ‖Q - (1 + ((1 / (m : ℝ) : ℝ) : ℂ) • X)‖ ≤ C2 / (m : ℝ) ^ 2 := by
      have h1 := exp_sub_one_add_bound_go (((1 / (m : ℝ) : ℝ) : ℂ) • X)
      have hnm : ‖((1 / (m : ℝ) : ℝ) : ℂ) • X‖ = ‖X‖ / (m : ℝ) := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hm_pos)]
        ring
      rw [hnm] at h1
      have hexp : Real.exp (‖X‖ / (m : ℝ)) ≤ Real.exp ‖X‖ :=
        Real.exp_le_exp.mpr (div_le_self (norm_nonneg X) hm_ge1)
      calc ‖Q - (1 + ((1 / (m : ℝ) : ℝ) : ℂ) • X)‖
          ≤ Real.exp (‖X‖ / (m : ℝ)) * (‖X‖ / (m : ℝ)) ^ 2 := h1
        _ ≤ Real.exp ‖X‖ * (‖X‖ / (m : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right hexp (sq_nonneg _)
        _ = C2 / (m : ℝ) ^ 2 := by dsimp only [C2]; rw [div_pow]; ring
    have hUQ_diff : ‖U m - Q‖ ≤ (C1 + C2) / (m : ℝ) ^ 2 := by
      have h1 : ‖U m - (1 + ((1 / (m : ℝ) : ℝ) : ℂ) • X)‖ ≤ C1 / (m : ℝ) ^ 2 := by
        have h := hU_approx m hm1; rwa [hl_sum] at h
      have hsplit : U m - Q =
          (U m - (1 + ((1 / (m : ℝ) : ℝ) : ℂ) • X)) - (Q - (1 + ((1 / (m : ℝ) : ℝ) : ℂ) • X)) := by
        abel
      rw [hsplit]
      have htri := norm_sub_le (U m - (1 + ((1 / (m : ℝ) : ℝ) : ℂ) • X))
        (Q - (1 + ((1 / (m : ℝ) : ℝ) : ℂ) • X))
      have hdiv_add : (C1 + C2) / (m : ℝ) ^ 2 = C1 / (m : ℝ) ^ 2 + C2 / (m : ℝ) ^ 2 := by ring
      linarith
    let R := 1 + K / (m : ℝ)
    have hR_ge1 : 1 ≤ R := by dsimp only [R]; linarith [div_nonneg hK hm_pos.le]
    have h1X : ‖1 + ((1 / (m : ℝ) : ℝ) : ℂ) • X‖ ≤ 1 + ‖X‖ / (m : ℝ) := by
      have htri := norm_add_le (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (((1 / (m : ℝ) : ℝ) : ℂ) • X)
      have hnm : ‖((1 / (m : ℝ) : ℝ) : ℂ) • X‖ = ‖X‖ / (m : ℝ) := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hm_pos)]
        ring
      have h1 := linfty_norm_one_le (N := M.repDim)
      linarith
    have hUm_norm : ‖U m‖ ≤ R := by
      have h1 := hU_approx m hm1; rw [hl_sum] at h1
      have htri := norm_add_le (U m - (1 + ((1 / (m : ℝ) : ℝ) : ℂ) • X))
        (1 + ((1 / (m : ℝ) : ℝ) : ℂ) • X)
      rw [sub_add_cancel] at htri
      have hdiv : C1 / (m : ℝ) ^ 2 ≤ C1 / (m : ℝ) := by
        rw [sq, div_mul_eq_div_div]; exact div_le_self (div_nonneg hC1 hm_pos.le) hm_ge1
      dsimp only [R, K]
      have : (‖X‖ + C1 + C2) / (m : ℝ) = ‖X‖ / (m : ℝ) + C1 / (m : ℝ) + C2 / (m : ℝ) := by ring
      have hc2nn : 0 ≤ C2 / (m : ℝ) := div_nonneg hC2 hm_pos.le
      linarith
    have hQ_norm : ‖Q‖ ≤ R := by
      have htri := norm_add_le (Q - (1 + ((1 / (m : ℝ) : ℝ) : ℂ) • X))
        (1 + ((1 / (m : ℝ) : ℝ) : ℂ) • X)
      rw [sub_add_cancel] at htri
      have hdiv : C2 / (m : ℝ) ^ 2 ≤ C2 / (m : ℝ) := by
        rw [sq, div_mul_eq_div_div]; exact div_le_self (div_nonneg hC2 hm_pos.le) hm_ge1
      dsimp only [R, K]
      have : (‖X‖ + C1 + C2) / (m : ℝ) = ‖X‖ / (m : ℝ) + C1 / (m : ℝ) + C2 / (m : ℝ) := by ring
      have hc1nn : 0 ≤ C1 / (m : ℝ) := div_nonneg hC1 hm_pos.le
      linarith
    have hRpow : R ^ m ≤ Real.exp K := by
      have h1 : R ≤ Real.exp (K / (m : ℝ)) := by
        dsimp only [R]; linarith [Real.add_one_le_exp (K / (m : ℝ))]
      calc R ^ m ≤ (Real.exp (K / (m : ℝ))) ^ m :=
            pow_le_pow_left₀ (by linarith) h1 m
        _ = Real.exp ((m : ℝ) * (K / (m : ℝ))) := (Real.exp_nat_mul _ m).symm
        _ = Real.exp K := by congr 1; field_simp [hm_pos.ne']
    have hpow_diff := norm_pow_sub_pow_le (U m) Q R linfty_norm_one_le hR_ge1 hUm_norm hQ_norm m
    rw [hQ_pow] at hpow_diff
    have hbound : ‖U m ^ m - NormedSpace.exp X‖ ≤ (C1 + C2) * Real.exp K / (m : ℝ) := by
      calc ‖U m ^ m - NormedSpace.exp X‖
          ≤ (m : ℝ) * R ^ m * ‖U m - Q‖ := hpow_diff
        _ ≤ (m : ℝ) * Real.exp K * ((C1 + C2) / (m : ℝ) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hRpow hm_pos.le) hUQ_diff
              (norm_nonneg _) (mul_nonneg hm_pos.le (Real.exp_pos K).le)
        _ = (C1 + C2) * Real.exp K / (m : ℝ) := by field_simp [hm_pos.ne']
    have hlt : (C1 + C2) * Real.exp K / (m : ℝ) < ε := by
      rw [div_lt_iff₀ hm_pos]
      have h1 : (C1 + C2) * Real.exp K / ε < (m : ℝ) :=
        lt_of_lt_of_le hN0 (by exact_mod_cast hmN)
      rw [div_lt_iff₀ hε] at h1
      linarith
    exact lt_of_le_of_lt hbound hlt
  have htend : Tendsto (fun m : ℕ => (U m) ^ m) atTop (𝓝 (NormedSpace.exp X)) := by
    have htend_LM : Tendsto (fun m : ℕ => LMat.mk ((U m) ^ m)) atTop (𝓝 (LMat.mk (NormedSpace.exp X))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      rcases hnorm_tend ε hε with ⟨N0, hN0⟩
      exact ⟨N0, fun m hm => by
        rw [dist_eq_norm, LMat_norm_eq, LMat_sub_val, LMat_mk_val, LMat_mk_val]
        exact hN0 m hm⟩
    exact (LMat_val_continuous M.repDim).continuousAt.tendsto.comp htend_LM
  have hmem_closed : NormedSpace.exp X ∈ Set.range M.ρ :=
    (isClosed_range_rho_linfty M).mem_of_tendsto htend
      (Filter.eventually_atTop.mpr ⟨1, fun m hm => hU_mem m hm⟩)
  exact hmem_closed

/-! ### 3. Cartan Local Exponential Chart via Inverse Function Theorem -/

private lemma exp_conjTranspose_go {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    (NormedSpace.exp A)ᴴ = NormedSpace.exp (Aᴴ) := by
  have hsumA : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • A ^ n) (NormedSpace.exp A) := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) A).hasSum
  have hsumAH : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (Aᴴ) ^ n) (NormedSpace.exp (Aᴴ)) := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) (Aᴴ)).hasSum
  have heval_cont : ∀ i j : Fin N, Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M i j) := by
    intro i j
    refine Metric.continuous_iff.mpr fun M ε hε => ⟨ε, hε, fun M' hM' => ?_⟩
    rw [dist_eq_norm] at hM' ⊢
    have hle : ‖(M' - M) i j‖ ≤ ‖M' - M‖ := by
      have h1 : ‖(M' - M) i j‖ ≤ ∑ c : Fin N, ‖(M' - M) i c‖ :=
        Finset.single_le_sum (fun c _ => norm_nonneg _) (Finset.mem_univ j)
      have h2 : ∑ c : Fin N, ‖(M' - M) i c‖ ≤ ‖M' - M‖ := by
        rw [Matrix.linfty_opNorm_def]
        have hsup : (∑ c : Fin N, ‖(M' - M) i c‖₊) ≤
            Finset.univ.sup (fun r : Fin N => ∑ c : Fin N, ‖(M' - M) r c‖₊) :=
          Finset.le_sup (f := fun r : Fin N => ∑ c : Fin N, ‖(M' - M) r c‖₊) (Finset.mem_univ i)
        simpa only [NNReal.coe_sum, coe_nnnorm] using NNReal.coe_le_coe.mpr hsup
      linarith
    simpa [Matrix.sub_apply] using lt_of_le_of_lt hle hM'
  ext i j
  have h1 : HasSum (fun n : ℕ => star ((((n.factorial : ℂ)⁻¹) • A ^ n) j i))
      (star ((NormedSpace.exp A) j i)) := by
    let φ : Matrix (Fin N) (Fin N) ℂ →+ ℂ :=
      { toFun := fun M => star (M j i)
        map_zero' := by simp
        map_add' := fun M₁ M₂ => by simp [Matrix.add_apply] }
    exact hsumA.map φ (continuous_star.comp (heval_cont j i))
  have h2 : HasSum (fun n : ℕ => ((((n.factorial : ℂ)⁻¹) • (Aᴴ) ^ n) i j))
      ((NormedSpace.exp (Aᴴ)) i j) := by
    let ψ : Matrix (Fin N) (Fin N) ℂ →+ ℂ :=
      { toFun := fun M => M i j
        map_zero' := by simp
        map_add' := fun M₁ M₂ => by simp [Matrix.add_apply] }
    exact hsumAH.map ψ (heval_cont i j)
  have hterm : ∀ n : ℕ,
      star ((((n.factorial : ℂ)⁻¹) • A ^ n) j i) = ((((n.factorial : ℂ)⁻¹) • (Aᴴ) ^ n) i j) := by
    intro n
    have hpow : (A ^ n)ᴴ = (Aᴴ) ^ n := by
      induction n with
      | zero => simp
      | succ k ih => rw [pow_succ', Matrix.conjTranspose_mul, ih, pow_succ]
    have hsm : (((n.factorial : ℂ)⁻¹) • A ^ n)ᴴ = ((n.factorial : ℂ)⁻¹) • (Aᴴ) ^ n := by
      rw [Matrix.conjTranspose_smul, hpow]
      congr 1; simp
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hsm i) j
  simp_rw [hterm] at h1
  simpa [Matrix.conjTranspose_apply] using h1.unique h2

private lemma exp_unitary_of_skew {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (hX : Xᴴ = -X) :
    (NormedSpace.exp X)ᴴ * NormedSpace.exp X = 1 := by
  rw [exp_conjTranspose_go, hX, ← mat_exp_add_of_commute (Commute.neg_left (Commute.refl X)),
    neg_add_cancel, NormedSpace.exp_zero]

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hmul : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma exp_eq_one_imp_zero_small {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℂ) :
    ‖Z‖ < 1 / 2 → NormedSpace.exp Z = 1 → Z = 0 := by
  intro hZ hexp
  have h1 := exp_sub_one_add_bound_go Z
  rw [hexp, show (1 : Matrix (Fin N) (Fin N) ℂ) - (1 + Z) = -Z by abel, norm_neg] at h1
  have hexp_lt : Real.exp ‖Z‖ < 2 :=
    lt_of_lt_of_le (Real.exp_lt_exp.mpr hZ) exp_half_le_two
  by_contra hne
  have hpos : 0 < ‖Z‖ := norm_pos_iff.mpr hne
  have hmul : Real.exp ‖Z‖ * ‖Z‖ < 1 := by nlinarith
  have hsq : Real.exp ‖Z‖ * ‖Z‖ ^ 2 < ‖Z‖ := by
    have := mul_lt_mul_of_pos_right hmul hpos
    linarith
  linarith

/-- Cartan local exponential chart for every `IsSimpleNonAbelianModel M`:
for any orthonormal tangent Lie-algebra basis `T` and any target radius `η > 0`, there exists
`ε > 0` such that every `g : M.G` with `‖M.ρ g - 1‖_HS < ε` equals `exp X` for some `X ∈ 𝔤`
with `‖X‖_HS < η`. -/
public theorem cartan_local_exp_chart (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
      X ∈ Submodule.span ℝ (Set.range T)) :
    ∀ η > 0, ∃ ε > 0, ∀ g : M.G, frobNormSq (M.ρ g - 1) < ε ^ 2 →
      ∃ X ∈ Submodule.span ℝ (Set.range T),
        frobNormSq X < η ^ 2 ∧ M.ρ g = NormedSpace.exp X := by
  let LM := LMat M.repDim
  have hval_cont : Continuous (LMat.val : LM → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :=
    LMat_val_continuous M.repDim
  have hmk_cont : Continuous (LMat.mk : Matrix (Fin M.repDim) (Fin M.repDim) ℂ → LM) :=
    LMat_mk_continuous M.repDim
  have hclosed_range_LM : IsClosed (LMat.mk '' Set.range M.ρ) := by
    rw [← Set.range_comp]
    exact (isCompact_range (hmk_cont.comp M.ρ_continuous)).isClosed
  have hcont_frobInner : ∀ B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Continuous (fun A : LM => frobInner B A.val) := by
    intro B
    have h1 : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => frobInner B A) := by
      unfold frobInner
      have heq : (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => ((Bᴴ * A).trace).re) =
          fun A => ∑ i : Fin M.repDim, ∑ k : Fin M.repDim, (Bᴴ i k * A k i).re := by
        funext A
        rw [Matrix.trace, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      rw [heq]
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
        Complex.continuous_re.comp (continuous_const.mul ((continuous_apply i).comp (continuous_apply k)))
    exact h1.comp hval_cont
  let π_g_lin : LM →ₗ[ℝ] LM :=
    { toFun := fun A => LMat.mk (∑ a : Fin M.dim, (frobInner (T a) A.val : ℂ) • T a)
      map_add' := fun A B => by
        change ∑ a : Fin M.dim, (frobInner (T a) (A.val + B.val) : ℂ) • T a =
          (∑ a : Fin M.dim, (frobInner (T a) A.val : ℂ) • T a) +
          (∑ a : Fin M.dim, (frobInner (T a) B.val : ℂ) • T a)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hadd : frobInner (T a) (A.val + B.val) = frobInner (T a) A.val + frobInner (T a) B.val := by
          unfold frobInner; rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
        rw [hadd, Complex.ofReal_add, add_smul]
      map_smul' := fun r A => by
        change ∑ a : Fin M.dim, (frobInner (T a) ((r : ℂ) • A.val) : ℂ) • T a =
          (r : ℂ) • ∑ a : Fin M.dim, (frobInner (T a) A.val : ℂ) • T a
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hsm : frobInner (T a) ((r : ℂ) • A.val) = r * frobInner (T a) A.val := by
          unfold frobInner; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
        rw [hsm, Complex.ofReal_mul, mul_smul] }
  let π_g : LM →L[ℝ] LM := π_g_lin.toContinuousLinearMap
  let π_skew_lin : LM →ₗ[ℝ] LM :=
    { toFun := fun A => LMat.mk (((1 / 2 : ℝ) : ℂ) • (A.val - A.valᴴ))
      map_add' := fun A B => by
        change ((1 / 2 : ℝ) : ℂ) • ((A.val + B.val) - (A.val + B.val)ᴴ) =
          ((1 / 2 : ℝ) : ℂ) • (A.val - A.valᴴ) + ((1 / 2 : ℝ) : ℂ) • (B.val - B.valᴴ)
        rw [Matrix.conjTranspose_add]; module
      map_smul' := fun r A => by
        change ((1 / 2 : ℝ) : ℂ) • ((r : ℂ) • A.val - ((r : ℂ) • A.val)ᴴ) =
          (r : ℂ) • (((1 / 2 : ℝ) : ℂ) • (A.val - A.valᴴ))
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, ← smul_sub, smul_comm] }
  let π_skew : LM →L[ℝ] LM := π_skew_lin.toContinuousLinearMap
  let π_gPerp_lin : LM →ₗ[ℝ] LM :=
    { toFun := fun A => π_skew_lin A - π_g_lin A
      map_add' := fun A B => by rw [map_add, map_add]; abel
      map_smul' := fun r A => by simp [map_smul, smul_sub] }
  let π_gPerp : LM →L[ℝ] LM := π_gPerp_lin.toContinuousLinearMap
  let π_herm_lin : LM →ₗ[ℝ] LM :=
    { toFun := fun A => LMat.mk (((1 / 2 : ℝ) : ℂ) • (A.val + A.valᴴ))
      map_add' := fun A B => by
        change ((1 / 2 : ℝ) : ℂ) • ((A.val + B.val) + (A.val + B.val)ᴴ) =
          ((1 / 2 : ℝ) : ℂ) • (A.val + A.valᴴ) + ((1 / 2 : ℝ) : ℂ) • (B.val + B.valᴴ)
        rw [Matrix.conjTranspose_add]; module
      map_smul' := fun r A => by
        change ((1 / 2 : ℝ) : ℂ) • ((r : ℂ) • A.val + ((r : ℂ) • A.val)ᴴ) =
          (r : ℂ) • (((1 / 2 : ℝ) : ℂ) • (A.val + A.valᴴ))
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, ← smul_add, smul_comm] }
  let π_herm : LM →L[ℝ] LM := π_herm_lin.toContinuousLinearMap
  have hdecomp : π_g + π_gPerp + π_herm = ContinuousLinearMap.id ℝ LM := by
    ext A
    apply (LMat.equiv M.repDim).injective
    change ((π_g A + π_gPerp A) + π_herm A).val = A.val
    have hperp_eq : π_gPerp A = π_skew A - π_g A := rfl
    rw [hperp_eq]
    have hcancel : (π_g A + (π_skew A - π_g A)) + π_herm A = π_skew A + π_herm A := by abel
    rw [hcancel]
    change ((1 / 2 : ℝ) : ℂ) • (A.val - A.valᴴ) + ((1 / 2 : ℝ) : ℂ) • (A.val + A.valᴴ) = A.val
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  have hπg_mem : ∀ A : LM, (π_g A).val ∈ Submodule.span ℝ (Set.range T) := by
    intro A
    change ∑ a : Fin M.dim, (frobInner (T a) A.val : ℂ) • T a ∈ Submodule.span ℝ (Set.range T)
    refine Submodule.sum_mem _ fun a _ => ?_
    change (frobInner (T a) A.val) • T a ∈ Submodule.span ℝ (Set.range T)
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hπg_skew : ∀ A : LM, (π_g A).valᴴ = -(π_g A).val := by
    intro A
    change (∑ a : Fin M.dim, (frobInner (T a) A.val : ℂ) • T a)ᴴ =
      -(∑ a : Fin M.dim, (frobInner (T a) A.val : ℂ) • T a)
    rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hskew a, smul_neg]
  have hπskew_skew : ∀ A : LM, (π_skew A).valᴴ = -(π_skew A).val := by
    intro A
    change (((1 / 2 : ℝ) : ℂ) • (A.val - A.valᴴ))ᴴ = -(((1 / 2 : ℝ) : ℂ) • (A.val - A.valᴴ))
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose,
      Complex.star_def, Complex.conj_ofReal, ← smul_neg, neg_sub]
  have hπgPerp_skew : ∀ A : LM, (π_gPerp A).valᴴ = -(π_gPerp A).val := by
    intro A
    change ((π_skew A).val - (π_g A).val)ᴴ = -((π_skew A).val - (π_g A).val)
    rw [Matrix.conjTranspose_sub, hπskew_skew A, hπg_skew A]; abel
  have hπherm_herm : ∀ A : LM, (π_herm A).valᴴ = (π_herm A).val := by
    intro A
    change (((1 / 2 : ℝ) : ℂ) • (A.val + A.valᴴ))ᴴ = ((1 / 2 : ℝ) : ℂ) • (A.val + A.valᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      Complex.star_def, Complex.conj_ofReal, add_comm]
  have hπgPerp_orth : ∀ (A : LM) (a : Fin M.dim), frobInner (T a) (π_gPerp A).val = 0 := by
    intro A a
    change frobInner (T a) ((π_skew A).val - (π_g A).val) = 0
    have hsub : frobInner (T a) ((π_skew A).val - (π_g A).val) =
        frobInner (T a) (π_skew A).val - frobInner (T a) (π_g A).val := by
      unfold frobInner; rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    have hskew_eq : frobInner (T a) (π_skew A).val = frobInner (T a) A.val := by
      unfold frobInner
      change (((T a)ᴴ * (((1 / 2 : ℝ) : ℂ) • (A.val - A.valᴴ))).trace).re = (((T a)ᴴ * A.val).trace).re
      have h1 : (((T a)ᴴ * A.valᴴ).trace).re = -(((T a)ᴴ * A.val).trace).re := by
        have ht : ((T a)ᴴ * A.valᴴ).trace = star ((A.val * T a).trace) := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul]
        rw [ht, Complex.star_def, Complex.conj_re, Matrix.trace_mul_comm A.val (T a)]
        have hta : ((T a)ᴴ * A.val).trace = -((T a * A.val).trace) := by
          rw [hskew a, Matrix.neg_mul, Matrix.trace_neg]
        rw [hta, Complex.neg_re, neg_neg]
      rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, h1]
      ring
    have hg_eq : frobInner (T a) (π_g A).val = frobInner (T a) A.val := by
      change frobInner (T a) (∑ b : Fin M.dim, (frobInner (T b) A.val : ℂ) • T b) = frobInner (T a) A.val
      have hsum : ∀ (s : Finset (Fin M.dim)),
          frobInner (T a) (∑ b ∈ s, (frobInner (T b) A.val : ℂ) • T b) =
            ∑ b ∈ s, frobInner (T b) A.val * frobInner (T a) (T b) := by
        intro s
        induction s using Finset.induction_on with
        | empty => unfold frobInner; simp
        | insert x s hx ih =>
          rw [Finset.sum_insert hx, Finset.sum_insert hx]
          have hadd : frobInner (T a) ((frobInner (T x) A.val : ℂ) • T x +
              ∑ b ∈ s, (frobInner (T b) A.val : ℂ) • T b) =
              frobInner (T a) ((frobInner (T x) A.val : ℂ) • T x) +
              frobInner (T a) (∑ b ∈ s, (frobInner (T b) A.val : ℂ) • T b) := by
            unfold frobInner; rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
          have hsm : frobInner (T a) ((frobInner (T x) A.val : ℂ) • T x) =
              frobInner (T x) A.val * frobInner (T a) (T x) := by
            unfold frobInner; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
              Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
          rw [hadd, hsm, ih]
      rw [hsum, Finset.sum_eq_single a]
      · rw [horth a a]; simp
      · intro b _ hba; rw [horth a b]; simp [Ne.symm hba]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    linarith
  -- Smooth map `F(A) = exp(π_g A) * exp(π_gPerp A) * exp(π_herm A)` on `LM` with `DF(0) = id`!
  let F : LM → LM := fun A =>
    NormedSpace.exp (π_g A) * NormedSpace.exp (π_gPerp A) * NormedSpace.exp (π_herm A)
  have hF0 : F 0 = 1 := by simp [F]
  have hF_deriv : HasStrictFDerivAt F (ContinuousLinearEquiv.refl ℝ LM : LM →L[ℝ] LM) 0 := by
    have hmul_strict : ∀ (f g : LM → LM) (f' g' : LM →L[ℝ] LM),
        f 0 = 1 → g 0 = 1 →
        HasStrictFDerivAt f f' 0 → HasStrictFDerivAt g g' 0 →
        HasStrictFDerivAt (fun A => f A * g A) (f' + g') 0 := by
      intro f g f' g' hf0 hg0 hf hg
      have hbm : HasStrictFDerivAt (fun p : LM × LM => p.1 * p.2)
          ((isBoundedBilinearMap_mul (𝕜 := ℝ) (A := LM)).deriv (f 0, g 0)) (f 0, g 0) :=
        (isBoundedBilinearMap_mul (𝕜 := ℝ) (A := LM)).hasStrictFDerivAt (f 0, g 0)
      have hc := hbm.comp (0 : LM) (hf.prodMk hg)
      have heq : ((isBoundedBilinearMap_mul (𝕜 := ℝ) (A := LM)).deriv (f 0, g 0)).comp (f'.prod g') =
          f' + g' := by
        ext A
        simp only [ContinuousLinearMap.comp_apply, IsBoundedBilinearMap.deriv_apply, hf0, hg0,
          one_mul, mul_one, add_comm]
        rfl
      exact heq ▸ hc
    have hcomp_exp : ∀ (L : LM →L[ℝ] LM),
        HasStrictFDerivAt (fun A : LM => NormedSpace.exp (L A)) L 0 := by
      intro L
      have hex : HasStrictFDerivAt (NormedSpace.exp : LM → LM) (ContinuousLinearMap.id ℝ LM) (L 0) := by
        rw [map_zero]; exact hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := LM)
      have hc := hex.comp (0 : LM) (L.hasStrictFDerivAt (x := (0 : LM)))
      exact (ContinuousLinearMap.id_comp L) ▸ hc
    have h1 := hcomp_exp π_g
    have h2 := hcomp_exp π_gPerp
    have h3 := hcomp_exp π_herm
    have h12 := hmul_strict (fun A => NormedSpace.exp (π_g A))
      (fun A => NormedSpace.exp (π_gPerp A)) π_g π_gPerp
      (by simp) (by simp) h1 h2
    have h123 := hmul_strict
      (fun A => NormedSpace.exp (π_g A) * NormedSpace.exp (π_gPerp A))
      (fun A => NormedSpace.exp (π_herm A)) (π_g + π_gPerp) π_herm
      (by simp) (by simp) h12 h3
    have hdeq : (π_g + π_gPerp) + π_herm = (ContinuousLinearEquiv.refl ℝ LM : LM →L[ℝ] LM) := by
      simpa using hdecomp
    rw [hdeq] at h123
    exact h123
  let e := hF_deriv.toOpenPartialHomeomorph F
  have h0_src : (0 : LM) ∈ e.source := hF_deriv.mem_toOpenPartialHomeomorph_source
  have h1_tgt : (1 : LM) ∈ e.target := by rw [← hF0]; exact e.map_source h0_src
  have he_symm_1 : e.symm 1 = 0 := by rw [← hF0]; exact e.left_inv h0_src
  have hcont_symm : ContinuousAt e.symm 1 := e.continuousOn_symm.continuousAt (e.open_target.mem_nhds h1_tgt)
  -- Step A: For unitary `U` sufficiently close to `1`, `π_herm (e.symm U) = 0`.
  have hball_herm : ∃ r1 > 0, ∀ U : LM, ‖U - 1‖ < r1 → U.valᴴ * U.val = 1 →
      U ∈ e.target ∧ π_herm (e.symm U) = 0 ∧
      U.val = NormedSpace.exp (π_g (e.symm U)).val * NormedSpace.exp (π_gPerp (e.symm U)).val := by
    have htgt_nhds : e.target ∈ 𝓝 (1 : LM) := e.open_target.mem_nhds h1_tgt
    have hsmall_nhds : {U : LM | ‖π_herm (e.symm U)‖ < 1 / 4} ∈ 𝓝 (1 : LM) := by
      have hcont_h : ContinuousAt (fun U : LM => ‖π_herm (e.symm U)‖) 1 :=
        (continuous_norm.comp π_herm.continuous).continuousAt.comp hcont_symm
      have h0 : ‖π_herm (e.symm 1)‖ = 0 := by rw [he_symm_1, map_zero, norm_zero]
      exact hcont_h.preimage_mem_nhds (Iio_mem_nhds (by linarith))
    rcases Metric.mem_nhds_iff.mp (Filter.inter_mem htgt_nhds hsmall_nhds) with ⟨r1, hr1, hsub⟩
    refine ⟨r1, hr1, fun U hU hunit => ?_⟩
    have hmem : U ∈ e.target ∩ {U : LM | ‖π_herm (e.symm U)‖ < 1 / 4} :=
      hsub (by rw [Metric.mem_ball, dist_eq_norm]; exact hU)
    have hUtgt : U ∈ e.target := hmem.1
    have hHsmall : ‖π_herm (e.symm U)‖ < 1 / 4 := hmem.2
    let A := e.symm U
    have hFA_LM : F A = U := e.right_inv hUtgt
    have hFA : NormedSpace.exp (π_g A).val * NormedSpace.exp (π_gPerp A).val *
        NormedSpace.exp (π_herm A).val = U.val := by
      have hval := congrArg LMat.val hFA_LM
      dsimp only [F] at hval
      rw [LMat_mul_val, LMat_mul_val, LMat_exp_val, LMat_exp_val, LMat_exp_val] at hval
      exact hval
    let W := NormedSpace.exp (π_g A).val * NormedSpace.exp (π_gPerp A).val
    have hW_unit : Wᴴ * W = 1 := by
      dsimp only [W]
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (NormedSpace.exp (π_g A).val)ᴴ (NormedSpace.exp (π_g A).val),
        exp_unitary_of_skew (π_g A).val (hπg_skew A), Matrix.one_mul,
        exp_unitary_of_skew (π_gPerp A).val (hπgPerp_skew A)]
    have hW_unit2 : W * Wᴴ = 1 := by
      have hmemW : W ∈ Matrix.unitaryGroup (Fin M.repDim) ℂ := Matrix.mem_unitaryGroup_iff'.mpr hW_unit
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hmemW
    have hEH_eq : NormedSpace.exp (π_herm A).val = Wᴴ * U.val := by
      calc NormedSpace.exp (π_herm A).val
          = 1 * NormedSpace.exp (π_herm A).val := (Matrix.one_mul _).symm
        _ = (Wᴴ * W) * NormedSpace.exp (π_herm A).val := by rw [hW_unit]
        _ = Wᴴ * (W * NormedSpace.exp (π_herm A).val) := Matrix.mul_assoc _ _ _
        _ = Wᴴ * U.val := by rw [hFA]
    have hEH_unit : (NormedSpace.exp (π_herm A).val)ᴴ * NormedSpace.exp (π_herm A).val = 1 := by
      rw [hEH_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc W Wᴴ U.val, hW_unit2, Matrix.one_mul, hunit]
    have hEH_herm : (NormedSpace.exp (π_herm A).val)ᴴ = NormedSpace.exp (π_herm A).val := by
      rw [exp_conjTranspose_go, hπherm_herm A]
    have h2H : NormedSpace.exp (((2 : ℝ) : ℂ) • (π_herm A).val) = 1 := by
      have hadd : ((2 : ℝ) : ℂ) • (π_herm A).val = (π_herm A).val + (π_herm A).val := by
        rw [show ((2 : ℝ) : ℂ) = 2 by norm_num, two_smul]
      rw [hadd, mat_exp_add_of_commute (Commute.refl _)]
      conv_lhs => arg 1; rw [← hEH_herm]
      exact hEH_unit
    have h2H_small : ‖((2 : ℝ) : ℂ) • (π_herm A).val‖ < 1 / 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      change 2 * ‖π_herm A‖ < 1 / 2
      linarith
    have h2H_zero : ((2 : ℝ) : ℂ) • (π_herm A).val = 0 := exp_eq_one_imp_zero_small _ h2H_small h2H
    have hH_zero_val : (π_herm A).val = 0 := by
      have := congrArg (fun M : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => ((1 / 2 : ℝ) : ℂ) • M) h2H_zero
      simpa [smul_smul] using this
    have hH_zero : π_herm A = 0 := hH_zero_val
    refine ⟨hUtgt, hH_zero, ?_⟩
    calc U.val = NormedSpace.exp (π_g A).val * NormedSpace.exp (π_gPerp A).val *
          NormedSpace.exp (π_herm A).val := hFA.symm
      _ = NormedSpace.exp (π_g A).val * NormedSpace.exp (π_gPerp A).val := by
          rw [hH_zero_val, NormedSpace.exp_zero, Matrix.mul_one]
  -- Step B: Cartan closed-subgroup theorem in `LM` (which is a clean MetricSpace!)
  rcases hball_herm with ⟨r1, hr1, hr1_prop⟩
  have hcartan : ∃ r2 > 0, ∀ g : M.G, ‖M.ρ g - 1‖ < r2 →
      LMat.mk (M.ρ g) ∈ e.target ∧ π_herm (e.symm (LMat.mk (M.ρ g))) = 0 ∧
      π_gPerp (e.symm (LMat.mk (M.ρ g))) = 0 := by
    by_contra hno
    push Not at hno
    have hex_seq : ∀ n : ℕ, ∃ g : M.G,
        ‖M.ρ g - 1‖ < min r1 (1 / ((n : ℝ) + 1)) ∧ π_gPerp (e.symm (LMat.mk (M.ρ g))) ≠ 0 := by
      intro n
      have hpos : 0 < min r1 (1 / ((n : ℝ) + 1)) := lt_min hr1 (by positivity)
      rcases hno (min r1 (1 / ((n : ℝ) + 1))) hpos with ⟨g, hg_lt, hg_bad⟩
      have h1 := hr1_prop (LMat.mk (M.ρ g)) (lt_of_lt_of_le hg_lt (min_le_left _ _)) (M.ρ_unitary g)
      exact ⟨g, hg_lt, hg_bad h1.1 h1.2.1⟩
    choose gseq hg_lt hg_ne using hex_seq
    let Yseq : ℕ → LM := fun n => π_gPerp (e.symm (LMat.mk (M.ρ (gseq n))))
    have hY_ne : ∀ n, Yseq n ≠ 0 := hg_ne
    have hY_norm_pos : ∀ n, 0 < ‖Yseq n‖ := fun n => norm_pos_iff.mpr (hY_ne n)
    have hrho_tend : Tendsto (fun n => LMat.mk (M.ρ (gseq n))) atTop (𝓝 (1 : LM)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / ε)
      refine ⟨N0, fun n hn => ?_⟩
      rw [dist_eq_norm, LMat_norm_eq, LMat_sub_val, LMat_mk_val, LMat_one_val]
      have h1 : ‖M.ρ (gseq n) - 1‖ < 1 / ((n : ℝ) + 1) :=
        lt_of_lt_of_le (hg_lt n) (min_le_right _ _)
      have h2 : 1 / ((n : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have : 1 / ε < (n : ℝ) + 1 := lt_of_lt_of_le hN0 (by
          have : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith)
        rw [div_lt_iff₀ hε] at this
        linarith
      exact lt_trans h1 h2
    have hY_tend : Tendsto Yseq atTop (𝓝 (0 : LM)) := by
      have h0 : π_gPerp (e.symm 1) = 0 := by rw [he_symm_1, map_zero]
      rw [← h0]
      exact (π_gPerp.continuous.continuousAt.comp hcont_symm).tendsto.comp hrho_tend
    have hexpY_mem : ∀ n : ℕ, NormedSpace.exp (Yseq n).val ∈ Set.range M.ρ := by
      intro n
      have h1 := hr1_prop (LMat.mk (M.ρ (gseq n))) (lt_of_lt_of_le (hg_lt n) (min_le_left _ _))
        (M.ρ_unitary (gseq n))
      have hXg_mem : NormedSpace.exp (π_g (e.symm (LMat.mk (M.ρ (gseq n))))).val ∈ Set.range M.ρ :=
        lie_exp_mem_range M T horth hexp _ (hπg_mem _)
      rcases hXg_mem with ⟨g1, hg1⟩
      refine ⟨g1⁻¹ * gseq n, ?_⟩
      rw [map_mul]
      have hmul : M.ρ g1 * NormedSpace.exp (Yseq n).val = M.ρ (gseq n) := by
        rw [hg1]; exact h1.2.2.symm
      have hinv : M.ρ g1⁻¹ * M.ρ g1 = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      calc M.ρ g1⁻¹ * M.ρ (gseq n)
          = M.ρ g1⁻¹ * (M.ρ g1 * NormedSpace.exp (Yseq n).val) := by rw [hmul]
        _ = (M.ρ g1⁻¹ * M.ρ g1) * NormedSpace.exp (Yseq n).val := (Matrix.mul_assoc _ _ _).symm
        _ = NormedSpace.exp (Yseq n).val := by rw [hinv, Matrix.one_mul]
    let Zseq : ℕ → LM := fun n => (‖Yseq n‖⁻¹ : ℝ) • Yseq n
    have hZ_sphere : ∀ n : ℕ, Zseq n ∈ Metric.sphere (0 : LM) 1 := by
      intro n
      rw [Metric.mem_sphere, dist_zero_right]
      dsimp only [Zseq]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hY_norm_pos n)),
        inv_mul_cancel₀ (hY_norm_pos n).ne']
    have hcomp_sph : IsCompact (Metric.sphere (0 : LM) 1) := isCompact_sphere (0 : LM) 1
    rcases hcomp_sph.tendsto_subseq hZ_sphere with ⟨Z, hZ_mem, φ, hφ_mono, hZ_tend⟩
    have hZ_norm : ‖Z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hZ_mem
    have hZ_skew : Z.valᴴ = -Z.val := by
      have hct : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => Aᴴ + A) := by
        refine continuous_pi fun i => continuous_pi fun j => ?_
        have h1 : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => star (A j i)) :=
          continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
        have h2 : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A i j) :=
          (continuous_apply j).comp (continuous_apply i)
        exact h1.add h2
      have ht : Tendsto (fun n => (Zseq (φ n)).valᴴ + (Zseq (φ n)).val) atTop (𝓝 (Z.valᴴ + Z.val)) :=
        (hct.comp hval_cont).continuousAt.tendsto.comp hZ_tend
      have h0seq : ∀ n, (Zseq (φ n)).valᴴ + (Zseq (φ n)).val = 0 := by
        intro n
        dsimp only [Zseq, Yseq]
        rw [LMat_rsmul_val, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          hπgPerp_skew, smul_neg, neg_add_cancel]
      simp_rw [h0seq] at ht
      exact eq_neg_of_add_eq_zero_left (tendsto_nhds_unique ht tendsto_const_nhds)
    have hZ_orth : ∀ a : Fin M.dim, frobInner (T a) Z.val = 0 := by
      intro a
      have ht := (hcont_frobInner (T a)).continuousAt.tendsto.comp hZ_tend
      have h0seq : ∀ n, frobInner (T a) (Zseq (φ n)).val = 0 := by
        intro n
        dsimp only [Zseq]
        rw [LMat_rsmul_val]
        have hsm : frobInner (T a) (((‖Yseq (φ n)‖⁻¹ : ℝ) : ℂ) • (Yseq (φ n)).val) =
            ‖Yseq (φ n)‖⁻¹ * frobInner (T a) (Yseq (φ n)).val := by
          unfold frobInner; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
        rw [hsm, hπgPerp_orth, mul_zero]
      have ht' : Tendsto (fun n => frobInner (T a) (Zseq (φ n)).val) atTop (𝓝 (frobInner (T a) Z.val)) := ht
      simp_rw [h0seq] at ht'
      exact tendsto_nhds_unique ht' tendsto_const_nhds
    have hZ_exp : ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • Z.val) := by
      intro t
      let kseq : ℕ → ℤ := fun n => ⌊t / ‖Yseq (φ n)‖⌋
      have hkY_tend : Tendsto (fun n => ((kseq n : ℝ) • Yseq (φ n))) atTop (𝓝 (t • Z)) := by
        have hrew : ∀ n, (kseq n : ℝ) • Yseq (φ n) =
            ((kseq n : ℝ) * ‖Yseq (φ n)‖) • Zseq (φ n) := by
          intro n
          dsimp only [Zseq]
          rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hY_norm_pos (φ n)).ne', mul_one]
        simp_rw [hrew]
        have hcoeff_tend : Tendsto (fun n => (kseq n : ℝ) * ‖Yseq (φ n)‖) atTop (𝓝 t) := by
          have hnorm_tend : Tendsto (fun n => ‖Yseq (φ n)‖) atTop (𝓝 (0 : ℝ)) := by
            have := (continuous_norm.continuousAt.tendsto.comp
              (hY_tend.comp hφ_mono.tendsto_atTop))
            simpa [Function.comp_def] using this
          rw [Metric.tendsto_atTop] at hnorm_tend ⊢
          intro ε hε
          rcases hnorm_tend ε hε with ⟨N0, hN0⟩
          refine ⟨N0, fun n hn => ?_⟩
          have hyn : ‖Yseq (φ n)‖ < ε := by
            have := hN0 n hn
            rwa [Real.dist_eq, sub_zero, abs_of_pos (hY_norm_pos (φ n))] at this
          have hfl1 : (kseq n : ℝ) ≤ t / ‖Yseq (φ n)‖ := Int.floor_le _
          have hfl2 : t / ‖Yseq (φ n)‖ - 1 < (kseq n : ℝ) := Int.sub_one_lt_floor _
          have hpos := hY_norm_pos (φ n)
          have h1 : (kseq n : ℝ) * ‖Yseq (φ n)‖ ≤ t := by
            have := mul_le_mul_of_nonneg_right hfl1 hpos.le
            rwa [div_mul_cancel₀ _ hpos.ne'] at this
          have h2 : t - ‖Yseq (φ n)‖ < (kseq n : ℝ) * ‖Yseq (φ n)‖ := by
            have := mul_lt_mul_of_pos_right hfl2 hpos
            rw [sub_mul, div_mul_cancel₀ _ hpos.ne', one_mul] at this
            exact this
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith
        exact hcoeff_tend.smul hZ_tend
      have hexp_tend : Tendsto (fun n => NormedSpace.exp ((kseq n : ℝ) • Yseq (φ n))) atTop
          (𝓝 (NormedSpace.exp (t • Z))) :=
        (NormedSpace.exp_continuous (𝔸 := LM)).continuousAt.tendsto.comp hkY_tend
      have hexp_mem : ∀ n, NormedSpace.exp ((kseq n : ℝ) • Yseq (φ n)) ∈ LMat.mk '' Set.range M.ρ := by
        intro n
        rcases hexpY_mem (φ n) with ⟨gn, hgn⟩
        refine ⟨M.ρ (gn ^ kseq n), ⟨gn ^ kseq n, rfl⟩, ?_⟩
        apply (LMat.equiv M.repDim).injective
        change M.ρ (gn ^ kseq n) = (NormedSpace.exp ((kseq n : ℝ) • Yseq (φ n))).val
        rw [LMat_exp_val]
        change M.ρ (gn ^ kseq n) = NormedSpace.exp (((kseq n : ℝ) : ℂ) • (Yseq (φ n)).val)
        cases hkn : kseq n with
        | ofNat m =>
          simp only [Int.ofNat_eq_natCast, Int.cast_natCast, zpow_natCast, map_pow, hgn]
          rw [← mat_exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ]
          simp
        | negSucc m =>
          have hpos_eq : NormedSpace.exp (((m + 1 : ℕ) : ℂ) • (Yseq (φ n)).val) = M.ρ (gn ^ (m + 1)) := by
            rw [map_pow, hgn, ← mat_exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ]
          have hneg_cast : (((Int.negSucc m : ℤ) : ℝ) : ℂ) = -((m + 1 : ℕ) : ℂ) := by
            push_cast; ring
          rw [hneg_cast, neg_smul]
          have hmul1 : NormedSpace.exp (-(((m + 1 : ℕ) : ℂ) • (Yseq (φ n)).val)) * M.ρ (gn ^ (m + 1)) = 1 := by
            rw [← hpos_eq, ← mat_exp_add_of_commute (Commute.neg_left (Commute.refl _)),
              neg_add_cancel, NormedSpace.exp_zero]
          have hmul_inv : M.ρ (gn ^ (m + 1)) * M.ρ (gn ^ (Int.negSucc m)) = 1 := by
            rw [← map_mul, zpow_negSucc, mul_inv_cancel, map_one]
          symm
          calc NormedSpace.exp (-(((m + 1 : ℕ) : ℂ) • (Yseq (φ n)).val))
              = NormedSpace.exp (-(((m + 1 : ℕ) : ℂ) • (Yseq (φ n)).val)) *
                  (M.ρ (gn ^ (m + 1)) * M.ρ (gn ^ (Int.negSucc m))) := by
                rw [hmul_inv, Matrix.mul_one]
            _ = (NormedSpace.exp (-(((m + 1 : ℕ) : ℂ) • (Yseq (φ n)).val)) * M.ρ (gn ^ (m + 1))) *
                  M.ρ (gn ^ (Int.negSucc m)) := (Matrix.mul_assoc _ _ _).symm
            _ = M.ρ (gn ^ (Int.negSucc m)) := by rw [hmul1, Matrix.one_mul]
      rcases hclosed_range_LM.mem_of_tendsto hexp_tend (Filter.Eventually.of_forall hexp_mem) with
        ⟨_, ⟨g, rfl⟩, hg_eq⟩
      refine ⟨g, ?_⟩
      have hval := congrArg LMat.val hg_eq
      rw [LMat_exp_val] at hval
      exact hval
    have hZ_in : Z.val ∈ Submodule.span ℝ (Set.range T) := hspan Z.val hZ_skew hZ_exp
    have hZ_exp_sum : Z.val = ∑ a : Fin M.dim, (frobInner (T a) Z.val : ℂ) • T a := by
      refine Submodule.span_induction
        (p := fun W _ => W = ∑ a : Fin M.dim, (frobInner (T a) W : ℂ) • T a) ?_ ?_ ?_ ?_ hZ_in
      · rintro _ ⟨b, rfl⟩
        rw [Finset.sum_eq_single b]
        · rw [horth b b]; simp
        · intro a _ hab; rw [horth a b]; simp [hab]
        · intro hb; exact (hb (Finset.mem_univ b)).elim
      · simp [frobInner]
      · intro x y _ _ hx hy
        conv_lhs => rw [hx, hy]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hadd : frobInner (T a) (x + y) = frobInner (T a) x + frobInner (T a) y := by
          unfold frobInner; rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
        rw [hadd, Complex.ofReal_add, add_smul]
      · intro r x _ hx
        have hrx : r • x = (r : ℂ) • x := rfl
        rw [hrx]
        conv_lhs => rw [hx]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hsm : frobInner (T a) ((r : ℂ) • x) = r * frobInner (T a) x := by
          unfold frobInner; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
        rw [hsm, Complex.ofReal_mul, mul_smul]
    simp_rw [hZ_orth] at hZ_exp_sum
    simp only [Complex.ofReal_zero, zero_smul, Finset.sum_const_zero] at hZ_exp_sum
    have hZ0 : Z = 0 := hZ_exp_sum
    rw [hZ0, norm_zero] at hZ_norm
    norm_num at hZ_norm
  -- Step C: Given `η > 0`, shrink `ε > 0` by continuity of `π_g ∘ e.symm` at `1`!
  intro η hη
  rcases hcartan with ⟨r2, hr2, hr2_prop⟩
  have hcont_g : ContinuousAt (fun U : LM => ‖π_g (e.symm U)‖) 1 :=
    (continuous_norm.comp π_g.continuous).continuousAt.comp hcont_symm
  have h0g : ‖π_g (e.symm 1)‖ = 0 := by rw [he_symm_1, map_zero, norm_zero]
  have hη_scaled : 0 < η / ((M.repDim : ℝ) + 1) := by positivity
  rcases Metric.mem_nhds_iff.mp (hcont_g.preimage_mem_nhds (Iio_mem_nhds (by linarith))) with
    ⟨r3, hr3, hr3_sub⟩
  let r_linfty : ℝ := min r2 r3
  have hr_linfty : 0 < r_linfty := lt_min hr2 hr3
  let ε : ℝ := r_linfty / (Real.sqrt (M.repDim : ℝ) + 1)
  have hε : 0 < ε := by positivity
  refine ⟨ε, hε, fun g hg => ?_⟩
  have hlinfty_lt : ‖M.ρ g - 1‖ < r_linfty := by
    by_cases hN0 : M.repDim = 0
    · have h0 : ‖M.ρ g - 1‖ = 0 := by
        have hsq := linfty_sq_le_frobNormSq_go (M.ρ g - 1)
        have : ‖M.ρ g - 1‖ ^ 2 ≤ 0 := by simpa [hN0] using hsq
        nlinarith [norm_nonneg (M.ρ g - 1)]
      linarith
    · have hsq := linfty_sq_le_frobNormSq_go (M.ρ g - 1)
      have hNpos : (0 : ℝ) < (M.repDim : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
      have h1 : ‖M.ρ g - 1‖ ^ 2 < (M.repDim : ℝ) * ε ^ 2 :=
        lt_of_le_of_lt hsq (mul_lt_mul_of_pos_left hg hNpos)
      have h2 : ‖M.ρ g - 1‖ < Real.sqrt (M.repDim : ℝ) * ε := by
        have hrhs : (Real.sqrt (M.repDim : ℝ) * ε) ^ 2 = (M.repDim : ℝ) * ε ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        nlinarith [norm_nonneg (M.ρ g - 1), mul_nonneg (Real.sqrt_nonneg (M.repDim : ℝ)) hε.le]
      have h3 : Real.sqrt (M.repDim : ℝ) * ε ≤ r_linfty := by
        dsimp only [ε]
        rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < Real.sqrt (M.repDim : ℝ) + 1)]
        nlinarith [hr_linfty]
      exact lt_of_lt_of_le h2 h3
  have hcar := hr2_prop g (lt_of_lt_of_le hlinfty_lt (min_le_left _ _))
  have hnormX : ‖(π_g (e.symm (LMat.mk (M.ρ g)))).val‖ < η / ((M.repDim : ℝ) + 1) :=
    hr3_sub (by
      rw [Metric.mem_ball, dist_eq_norm, LMat_norm_eq, LMat_sub_val, LMat_mk_val, LMat_one_val]
      exact lt_of_lt_of_le hlinfty_lt (min_le_right _ _))
  refine ⟨(π_g (e.symm (LMat.mk (M.ρ g)))).val, hπg_mem _, ?_, ?_⟩
  · have hfs := frobNormSq_le_linfty_sq_go (π_g (e.symm (LMat.mk (M.ρ g)))).val
    have hmul : (M.repDim : ℝ) * ‖(π_g (e.symm (LMat.mk (M.ρ g)))).val‖ < η := by
      calc (M.repDim : ℝ) * ‖(π_g (e.symm (LMat.mk (M.ρ g)))).val‖
          ≤ (M.repDim : ℝ) * (η / ((M.repDim : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hnormX.le (Nat.cast_nonneg _)
        _ < ((M.repDim : ℝ) + 1) * (η / ((M.repDim : ℝ) + 1)) :=
            mul_lt_mul_of_pos_right (lt_add_one (M.repDim : ℝ)) hη_scaled
        _ = η := mul_div_cancel₀ η (by positivity)
    have hsq : ((M.repDim : ℝ) * ‖(π_g (e.symm (LMat.mk (M.ρ g)))).val‖) ^ 2 < η ^ 2 := by
      nlinarith [mul_nonneg (Nat.cast_nonneg M.repDim) (norm_nonneg (π_g (e.symm (LMat.mk (M.ρ g)))).val)]
    have hrew : ((M.repDim : ℝ) ^ 2) * ‖(π_g (e.symm (LMat.mk (M.ρ g)))).val‖ ^ 2 =
        ((M.repDim : ℝ) * ‖(π_g (e.symm (LMat.mk (M.ρ g)))).val‖) ^ 2 := by ring
    linarith
  · have hFA_LM : F (e.symm (LMat.mk (M.ρ g))) = LMat.mk (M.ρ g) := e.right_inv hcar.1
    dsimp only [F] at hFA_LM
    rw [hcar.2.1, hcar.2.2, NormedSpace.exp_zero, mul_one, mul_one] at hFA_LM
    have hval := congrArg LMat.val hFA_LM
    rw [LMat_exp_val] at hval
    exact hval.symm

/-! ### 4. Strong Convexity & Uniform Unique Nearest-Point Tube Radius `δ > 0` -/

private lemma hasDerivAt_frobNormSq_exp {N : ℕ}
    (B X : Matrix (Fin N) (Fin N) ℂ) (hX : Xᴴ = -X) (t : ℝ) :
    HasDerivAt (fun s : ℝ => frobNormSq (B - NormedSpace.exp ((s : ℂ) • X)))
      (-2 * ((Bᴴ * (NormedSpace.exp ((t : ℂ) • X) * X)).trace).re) t := by
  have hunit : ∀ s : ℝ, frobNormSq (NormedSpace.exp ((s : ℂ) • X)) = (N : ℝ) := by
    intro s
    have hs : ((s : ℂ) • X)ᴴ = -((s : ℂ) • X) := by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hX, smul_neg]
    unfold frobNormSq frobInner
    rw [exp_unitary_of_skew _ hs, Matrix.trace_one, Fintype.card_fin]
    simp
  have hrew : (fun s : ℝ => frobNormSq (B - NormedSpace.exp ((s : ℂ) • X))) =
      fun s : ℝ => frobNormSq B + (N : ℝ) - 2 * ((Bᴴ * NormedSpace.exp ((s : ℂ) • X)).trace).re := by
    funext s
    have hsplit : frobNormSq (B - NormedSpace.exp ((s : ℂ) • X)) =
        frobNormSq B + frobNormSq (NormedSpace.exp ((s : ℂ) • X)) -
          2 * frobInner B (NormedSpace.exp ((s : ℂ) • X)) := by
      unfold frobNormSq frobInner
      rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
        Complex.sub_re, Complex.sub_re, Complex.sub_re]
      have hcomm : (((NormedSpace.exp ((s : ℂ) • X))ᴴ * B).trace).re =
          ((Bᴴ * NormedSpace.exp ((s : ℂ) • X)).trace).re := by
        have ht : ((NormedSpace.exp ((s : ℂ) • X))ᴴ * B).trace =
            star ((Bᴴ * NormedSpace.exp ((s : ℂ) • X)).trace) := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        rw [ht, Complex.star_def, Complex.conj_re]
      linarith
    rw [hsplit, hunit s]
    rfl
  rw [hrew]
  have hexp_d : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • LMat.mk X))
      (NormedSpace.exp (t • LMat.mk X) * LMat.mk X) t := by
    have h := (hasStrictFDerivAt_exp_smul_const (𝕂 := ℝ) (𝕊 := ℝ) (𝔸 := LMat N) (LMat.mk X) t).hasFDerivAt.hasDerivAt
    convert h using 1
    change NormedSpace.exp (t • LMat.mk X) * LMat.mk X =
      NormedSpace.exp (t • LMat.mk X) • ((1 : ℝ) • LMat.mk X)
    simp [smul_eq_mul]
  let L : LMat N →L[ℝ] ℝ :=
    ({ toFun := fun A => ((Bᴴ * A.val).trace).re
       map_add' := fun A₁ A₂ => by
         change ((Bᴴ * (A₁.val + A₂.val)).trace).re = _
         rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
       map_smul' := fun r A => by
         change ((Bᴴ * ((r : ℂ) • A.val)).trace).re = r * ((Bᴴ * A.val).trace).re
         rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
           Complex.ofReal_re, Complex.ofReal_im]; ring } :
      LMat N →ₗ[ℝ] ℝ).toContinuousLinearMap
  have hLd : HasDerivAt (fun s : ℝ => L (NormedSpace.exp (s • LMat.mk X)))
      (L (NormedSpace.exp (t • LMat.mk X) * LMat.mk X)) t :=
    L.hasFDerivAt.comp_hasDerivAt t hexp_d
  have hsub : HasDerivAt (fun s : ℝ => frobNormSq B + (N : ℝ) - 2 * L (NormedSpace.exp (s • LMat.mk X)))
      (0 - 2 * L (NormedSpace.exp (t • LMat.mk X) * LMat.mk X)) t :=
    (hasDerivAt_const t (frobNormSq B + (N : ℝ))).sub (hLd.const_mul 2)
  have hLval : ∀ s : ℝ, L (NormedSpace.exp (s • LMat.mk X)) =
      ((Bᴴ * NormedSpace.exp ((s : ℂ) • X)).trace).re := by
    intro s; change ((Bᴴ * (NormedSpace.exp (s • LMat.mk X)).val).trace).re = _
    rw [LMat_exp_val]; rfl
  have hLval' : L (NormedSpace.exp (t • LMat.mk X) * LMat.mk X) =
      ((Bᴴ * (NormedSpace.exp ((t : ℂ) • X) * X)).trace).re := by
    change ((Bᴴ * ((NormedSpace.exp (t • LMat.mk X)).val * X)).trace).re = _
    rw [LMat_exp_val]; rfl
  simp_rw [hLval, hLval'] at hsub
  simpa using hsub

private lemma hasDerivAt_frobNormSq_exp_snd {N : ℕ}
    (B X : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => -2 * ((Bᴴ * (NormedSpace.exp ((s : ℂ) • X) * X)).trace).re)
      (-2 * ((Bᴴ * (NormedSpace.exp ((t : ℂ) • X) * (X * X))).trace).re) t := by
  have hexp_d : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • LMat.mk X))
      (NormedSpace.exp (t • LMat.mk X) * LMat.mk X) t := by
    have h := (hasStrictFDerivAt_exp_smul_const (𝕂 := ℝ) (𝕊 := ℝ) (𝔸 := LMat N) (LMat.mk X) t).hasFDerivAt.hasDerivAt
    convert h using 1
    change NormedSpace.exp (t • LMat.mk X) * LMat.mk X =
      NormedSpace.exp (t • LMat.mk X) • ((1 : ℝ) • LMat.mk X)
    simp [smul_eq_mul]
  let L : LMat N →L[ℝ] ℝ :=
    ({ toFun := fun A => ((Bᴴ * (A.val * X)).trace).re
       map_add' := fun A₁ A₂ => by
         change ((Bᴴ * ((A₁.val + A₂.val) * X)).trace).re = _
         rw [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
       map_smul' := fun r A => by
         change ((Bᴴ * (((r : ℂ) • A.val) * X)).trace).re = r * ((Bᴴ * (A.val * X)).trace).re
         rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
           Complex.ofReal_re, Complex.ofReal_im]; ring } :
      LMat N →ₗ[ℝ] ℝ).toContinuousLinearMap
  have hLd : HasDerivAt (fun s : ℝ => L (NormedSpace.exp (s • LMat.mk X)))
      (L (NormedSpace.exp (t • LMat.mk X) * LMat.mk X)) t :=
    L.hasFDerivAt.comp_hasDerivAt t hexp_d
  have hLval : ∀ s : ℝ, L (NormedSpace.exp (s • LMat.mk X)) =
      ((Bᴴ * (NormedSpace.exp ((s : ℂ) • X) * X)).trace).re := by
    intro s; change ((Bᴴ * ((NormedSpace.exp (s • LMat.mk X)).val * X)).trace).re = _
    rw [LMat_exp_val]; rfl
  have hLval' : L (NormedSpace.exp (t • LMat.mk X) * LMat.mk X) =
      ((Bᴴ * (NormedSpace.exp ((t : ℂ) • X) * (X * X))).trace).re := by
    change ((Bᴴ * (((NormedSpace.exp (t • LMat.mk X)).val * X) * X)).trace).re = _
    rw [LMat_exp_val, Matrix.mul_assoc]; rfl
  have hmul := hLd.const_mul (-2 : ℝ)
  simp_rw [hLval, hLval'] at hmul
  exact hmul

/-- Uniform tubular nearest-point uniqueness theorem for every eligible compact Lie group model:
there exists `δ > 0` such that inside the open `δ`-tube `{A | ∃ g, ‖A - ρ(g)‖_HS² < δ²}`,
the nearest point `g ∈ M.G` minimizing `‖A - ρ(g)‖_HS²` is UNIQUE. -/
public theorem exists_unique_nearest_tube_radius (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M) :
    ∃ δ > 0, ∀ (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      (∃ g : M.G, frobNormSq (A - M.ρ g) < δ ^ 2) →
      ∀ g₁ g₂ : M.G,
        (∀ g : M.G, frobNormSq (A - M.ρ g₁) ≤ frobNormSq (A - M.ρ g)) →
        (∀ g : M.G, frobNormSq (A - M.ρ g₂) ≤ frobNormSq (A - M.ρ g)) →
        g₁ = g₂ := by
  rcases hM.has_orthonormal_lie_basis with ⟨T, hskew, horth, hexp, hspan, _, _, _⟩
  let η : ℝ := 1 / (8 * ((M.repDim : ℝ) + 1) ^ 2)
  have hη : 0 < η := by positivity
  rcases cartan_local_exp_chart M T hskew horth hexp hspan η hη with ⟨ε, hε, hchart⟩
  let δ : ℝ := min (1 / 4 : ℝ) (ε / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  refine ⟨δ, hδ, fun A htube g₁ g₂ hg₁ hg₂ => ?_⟩
  rcases htube with ⟨g₀, hg₀⟩
  have hAg1 : frobNormSq (A - M.ρ g₁) < δ ^ 2 := lt_of_le_of_lt (hg₁ g₀) hg₀
  have hAg2 : frobNormSq (A - M.ρ g₂) < δ ^ 2 := lt_of_le_of_lt (hg₂ g₀) hg₀
  -- Triangle inequality in Frobenius norm: `‖M.ρ (g₁⁻¹ * g₂) - 1‖_HS < 2 δ ≤ ε`
  have hfrob_mul_left : ∀ (u : M.G) (C : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      frobNormSq (M.ρ u * C) = frobNormSq C := by
    intro u C
    unfold frobNormSq frobInner
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (M.ρ u)ᴴ (M.ρ u) C,
      M.ρ_unitary u, Matrix.one_mul]
  have hrho_inv : ∀ u : M.G, M.ρ u⁻¹ = (M.ρ u)ᴴ := by
    intro u
    have hmul : M.ρ u * M.ρ u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    calc M.ρ u⁻¹ = 1 * M.ρ u⁻¹ := (Matrix.one_mul _).symm
      _ = ((M.ρ u)ᴴ * M.ρ u) * M.ρ u⁻¹ := by rw [M.ρ_unitary u]
      _ = (M.ρ u)ᴴ * (M.ρ u * M.ρ u⁻¹) := Matrix.mul_assoc _ _ _
      _ = (M.ρ u)ᴴ := by rw [hmul, Matrix.mul_one]
  have hfrob_tri : ∀ (P Q : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      Real.sqrt (frobNormSq (P + Q)) ≤ Real.sqrt (frobNormSq P) + Real.sqrt (frobNormSq Q) := by
    intro P Q
    have hexp_pq : frobNormSq (P + Q) = frobNormSq P + 2 * frobInner P Q + frobNormSq Q := by
      unfold frobNormSq frobInner
      rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
        Complex.add_re, Complex.add_re, Complex.add_re]
      have hcomm : ((Qᴴ * P).trace).re = ((Pᴴ * Q).trace).re := by
        have ht : (Qᴴ * P).trace = star ((Pᴴ * Q).trace) := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        rw [ht, Complex.star_def, Complex.conj_re]
      linarith
    have hcs := frobInner_abs_le_go P Q
    have hle : frobNormSq (P + Q) ≤ (Real.sqrt (frobNormSq P) + Real.sqrt (frobNormSq Q)) ^ 2 := by
      rw [hexp_pq, add_sq, Real.sq_sqrt (frobNormSq_nonneg_go P), Real.sq_sqrt (frobNormSq_nonneg_go Q)]
      linarith [le_abs_self (frobInner P Q)]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hle⟩
  have hg12_eq : frobNormSq (M.ρ (g₁⁻¹ * g₂) - 1) = frobNormSq (M.ρ g₂ - M.ρ g₁) := by
    have hrew : M.ρ g₂ - M.ρ g₁ = M.ρ g₁ * (M.ρ (g₁⁻¹ * g₂) - 1) := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← map_mul, mul_inv_cancel_left]
    rw [hrew, hfrob_mul_left]
  have hg12_lt : frobNormSq (M.ρ (g₁⁻¹ * g₂) - 1) < ε ^ 2 := by
    rw [hg12_eq]
    have hsplit : M.ρ g₂ - M.ρ g₁ = -(A - M.ρ g₂) + (A - M.ρ g₁) := by abel
    have hneg : frobNormSq (-(A - M.ρ g₂)) = frobNormSq (A - M.ρ g₂) := by
      unfold frobNormSq frobInner
      rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    have hs1 : Real.sqrt (frobNormSq (A - M.ρ g₁)) < δ := by
      rwa [Real.sqrt_lt' hδ]
    have hs2 : Real.sqrt (frobNormSq (A - M.ρ g₂)) < δ := by
      rwa [Real.sqrt_lt' hδ]
    have htri := hfrob_tri (-(A - M.ρ g₂)) (A - M.ρ g₁)
    rw [← hsplit, hneg] at htri
    have hlt2δ : Real.sqrt (frobNormSq (M.ρ g₂ - M.ρ g₁)) < 2 * δ := by linarith
    have hltε : Real.sqrt (frobNormSq (M.ρ g₂ - M.ρ g₁)) < ε :=
      lt_of_lt_of_le hlt2δ (by dsimp only [δ]; linarith [min_le_right (1 / 4 : ℝ) (ε / 2)])
    rwa [Real.sqrt_lt' hε] at hltε
  -- Extract `X ∈ 𝔤` with `frobNormSq X < η²` and `M.ρ (g₁⁻¹ * g₂) = exp X`
  rcases hchart (g₁⁻¹ * g₂) hg12_lt with ⟨X, hX_mem, hX_small, hX_exp⟩
  have hX_skew : Xᴴ = -X := by
    refine Submodule.span_induction (p := fun Y _ => Yᴴ = -Y) ?_ ?_ ?_ ?_ hX_mem
    · rintro _ ⟨a, rfl⟩; exact hskew a
    · simp
    · intro x y _ _ hx hy; rw [Matrix.conjTranspose_add, hx, hy]; abel
    · intro r x _ hx
      change ((r : ℂ) • x)ᴴ = -((r : ℂ) • x)
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hx, smul_neg]
  let B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ := (M.ρ g₁)ᴴ * A
  have hB1 : frobNormSq (B - 1) < (1 / 4 : ℝ) ^ 2 := by
    have hrew : A - M.ρ g₁ = M.ρ g₁ * (B - 1) := by
      dsimp only [B]
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc]
      have hU2 : M.ρ g₁ * (M.ρ g₁)ᴴ = 1 := by
        rw [← hrho_inv, ← map_mul, mul_inv_cancel, map_one]
      rw [hU2, Matrix.one_mul]
    rw [hrew, hfrob_mul_left] at hAg1
    have hδle : δ ≤ 1 / 4 := min_le_left _ _
    have hsq : δ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hδ.le hδle 2
    linarith
  -- Global minimality of `h(t) = frobNormSq (B - exp(t X))` at `t = 0` and `t = 1`
  let h : ℝ → ℝ := fun t => frobNormSq (B - NormedSpace.exp ((t : ℂ) • X))
  have hh_ge : ∀ t : ℝ, h 0 ≤ h t := by
    intro t
    have htX_mem : t • X ∈ Submodule.span ℝ (Set.range T) := Submodule.smul_mem _ t hX_mem
    rcases lie_exp_mem_range M T horth hexp (t • X) htX_mem with ⟨gt, hgt⟩
    have h0_eq : h 0 = frobNormSq (A - M.ρ g₁) := by
      dsimp only [h, B]
      simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]
      have hrew : A - M.ρ g₁ = M.ρ g₁ * ((M.ρ g₁)ᴴ * A - 1) := by
        rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← hrho_inv, ← map_mul,
          mul_inv_cancel, map_one, Matrix.one_mul]
      rw [hrew, hfrob_mul_left]
    have ht_eq : h t = frobNormSq (A - M.ρ (g₁ * gt)) := by
      dsimp only [h, B]
      have hgt' : M.ρ gt = NormedSpace.exp ((t : ℂ) • X) := hgt
      have hrew : A - M.ρ (g₁ * gt) = M.ρ g₁ * ((M.ρ g₁)ᴴ * A - NormedSpace.exp ((t : ℂ) • X)) := by
        rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← hrho_inv, ← map_mul, mul_inv_cancel, map_one,
          Matrix.one_mul, map_mul, ← hgt']
      rw [hrew, hfrob_mul_left]
    rw [h0_eq, ht_eq]
    exact hg₁ (g₁ * gt)
  have hh1_eq : h 1 = h 0 := by
    have h1_eq : h 1 = frobNormSq (A - M.ρ g₂) := by
      dsimp only [h, B]
      simp only [Complex.ofReal_one, one_smul]
      rw [← hX_exp]
      have hrew : A - M.ρ g₂ = M.ρ g₁ * ((M.ρ g₁)ᴴ * A - M.ρ (g₁⁻¹ * g₂)) := by
        rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← hrho_inv, ← map_mul, mul_inv_cancel, map_one,
          Matrix.one_mul, ← map_mul, mul_inv_cancel_left]
      rw [hrew, hfrob_mul_left]
    have h0_eq : h 0 = frobNormSq (A - M.ρ g₁) := by
      dsimp only [h, B]
      simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]
      have hrew : A - M.ρ g₁ = M.ρ g₁ * ((M.ρ g₁)ᴴ * A - 1) := by
        rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← hrho_inv, ← map_mul,
          mul_inv_cancel, map_one, Matrix.one_mul]
      rw [hrew, hfrob_mul_left]
    rw [h1_eq, h0_eq]
    exact le_antisymm (hg₂ g₁) (hg₁ g₂)
  let h' : ℝ → ℝ := fun t => -2 * ((Bᴴ * (NormedSpace.exp ((t : ℂ) • X) * X)).trace).re
  let h'' : ℝ → ℝ := fun t => -2 * ((Bᴴ * (NormedSpace.exp ((t : ℂ) • X) * (X * X))).trace).re
  have hmin0 : IsLocalMin h 0 := Filter.Eventually.of_forall hh_ge
  have hh'_0 : h' 0 = 0 := hmin0.hasDerivAt_eq_zero (hasDerivAt_frobNormSq_exp B X hX_skew 0)
  have hh'_1 : h' 1 = 0 := by
    have hmin1 : IsLocalMin h 1 := Filter.Eventually.of_forall fun t => by rw [hh1_eq]; exact hh_ge t
    exact hmin1.hasDerivAt_eq_zero (hasDerivAt_frobNormSq_exp B X hX_skew 1)
  have hcont_h' : ContinuousOn h' (Set.Icc (0 : ℝ) 1) :=
    fun t _ => (hasDerivAt_frobNormSq_exp_snd B X t).continuousAt.continuousWithinAt
  rcases exists_hasDerivAt_eq_zero (by norm_num : (0 : ℝ) < 1) hcont_h' (by rw [hh'_0, hh'_1])
    (fun t _ => hasDerivAt_frobNormSq_exp_snd B X t) with ⟨ξ, hξ, hh''_zero⟩
  -- Lower bound `h'' ξ ≥ frobNormSq X` on `ξ ∈ (0, 1)`!
  have hξ_le : |ξ| ≤ 1 := by
    rw [abs_of_pos hξ.1]; exact le_of_lt hξ.2
  have hexp_ξ_small : Real.sqrt (frobNormSq (NormedSpace.exp ((ξ : ℂ) • X) - 1)) < 1 / 4 := by
    by_cases hN0 : M.repDim = 0
    · have h0 : frobNormSq (NormedSpace.exp ((ξ : ℂ) • X) - 1) = 0 := by
        rw [frobNormSq_eq_sum_normSq]; simp [hN0]
      rw [h0, Real.sqrt_zero]; norm_num
    · have hX_linf : ‖X‖ < Real.sqrt (M.repDim : ℝ) * η := by
        have hsq := linfty_sq_le_frobNormSq_go X
        have hNpos : (0 : ℝ) < (M.repDim : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
        have h1 : ‖X‖ ^ 2 < (Real.sqrt (M.repDim : ℝ) * η) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          exact lt_of_le_of_lt hsq (mul_lt_mul_of_pos_left hX_small hNpos)
        nlinarith [norm_nonneg X, mul_nonneg (Real.sqrt_nonneg (M.repDim : ℝ)) hη.le]
      have hξX_linf : ‖(ξ : ℂ) • X‖ ≤ Real.sqrt (M.repDim : ℝ) * η := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        calc |ξ| * ‖X‖ ≤ 1 * ‖X‖ := mul_le_mul_of_nonneg_right hξ_le (norm_nonneg X)
          _ = ‖X‖ := one_mul _
          _ ≤ Real.sqrt (M.repDim : ℝ) * η := hX_linf.le
      have hsqrt_le : Real.sqrt (M.repDim : ℝ) ≤ (M.repDim : ℝ) + 1 := by
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg M.repDim), Real.sqrt_nonneg (M.repDim : ℝ)]
      have hξX_le_18 : ‖(ξ : ℂ) • X‖ ≤ 1 / (8 * ((M.repDim : ℝ) + 1)) := by
        calc ‖(ξ : ℂ) • X‖
            ≤ ((M.repDim : ℝ) + 1) * η := hξX_linf.trans (mul_le_mul_of_nonneg_right hsqrt_le hη.le)
          _ = 1 / (8 * ((M.repDim : ℝ) + 1)) := by dsimp only [η]; field_simp
      have hexp_le2 : Real.exp ‖(ξ : ℂ) • X‖ ≤ 2 := by
        have hle : ‖(ξ : ℂ) • X‖ ≤ 1 / 2 :=
          hξX_le_18.trans (by
            rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
            linarith [Nat.cast_nonneg (α := ℝ) M.repDim])
        exact (Real.exp_le_exp.mpr hle).trans exp_half_le_two
      have hdiff_linf : ‖NormedSpace.exp ((ξ : ℂ) • X) - 1‖ ≤ 1 / (4 * ((M.repDim : ℝ) + 1)) := by
        calc ‖NormedSpace.exp ((ξ : ℂ) • X) - 1‖
            ≤ Real.exp ‖(ξ : ℂ) • X‖ * ‖(ξ : ℂ) • X‖ := exp_sub_one_bound_go _
          _ ≤ 2 * (1 / (8 * ((M.repDim : ℝ) + 1))) :=
              mul_le_mul hexp_le2 hξX_le_18 (norm_nonneg _) (by norm_num)
          _ = 1 / (4 * ((M.repDim : ℝ) + 1)) := by field_simp; ring
      have hfrob_le := frobNormSq_le_linfty_sq_go (NormedSpace.exp ((ξ : ℂ) • X) - 1)
      have hmul_lt : (M.repDim : ℝ) * ‖NormedSpace.exp ((ξ : ℂ) • X) - 1‖ < 1 / 4 := by
        calc (M.repDim : ℝ) * ‖NormedSpace.exp ((ξ : ℂ) • X) - 1‖
            ≤ (M.repDim : ℝ) * (1 / (4 * ((M.repDim : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left hdiff_linf (Nat.cast_nonneg _)
          _ < ((M.repDim : ℝ) + 1) * (1 / (4 * ((M.repDim : ℝ) + 1))) :=
              mul_lt_mul_of_pos_right (lt_add_one (M.repDim : ℝ)) (by positivity)
          _ = 1 / 4 := by field_simp
      have hsq_lt : frobNormSq (NormedSpace.exp ((ξ : ℂ) • X) - 1) < (1 / 4 : ℝ) ^ 2 := by
        have hrew : ((M.repDim : ℝ) ^ 2) * ‖NormedSpace.exp ((ξ : ℂ) • X) - 1‖ ^ 2 =
            ((M.repDim : ℝ) * ‖NormedSpace.exp ((ξ : ℂ) • X) - 1‖) ^ 2 := by ring
        nlinarith [mul_nonneg (Nat.cast_nonneg M.repDim) (norm_nonneg (NormedSpace.exp ((ξ : ℂ) • X) - 1))]
      rwa [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 4)]
  -- Compute `E := Bᴴ * exp(ξ X) - 1` and show `√(frobNormSq E) < 1 / 2`
  let E : Matrix (Fin M.repDim) (Fin M.repDim) ℂ := Bᴴ * NormedSpace.exp ((ξ : ℂ) • X) - 1
  have hE_small : Real.sqrt (frobNormSq E) < 1 / 2 := by
    have hEsplit : E = (Bᴴ - 1) * NormedSpace.exp ((ξ : ℂ) • X) + (NormedSpace.exp ((ξ : ℂ) • X) - 1) := by
      dsimp only [E]; noncomm_ring
    have hexp_unit : (NormedSpace.exp ((ξ : ℂ) • X))ᴴ * NormedSpace.exp ((ξ : ℂ) • X) = 1 :=
      exp_unitary_of_skew ((ξ : ℂ) • X) (by
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hX_skew, smul_neg])
    have hexp_unit2 : NormedSpace.exp ((ξ : ℂ) • X) * (NormedSpace.exp ((ξ : ℂ) • X))ᴴ = 1 := by
      have hmem : NormedSpace.exp ((ξ : ℂ) • X) ∈ Matrix.unitaryGroup (Fin M.repDim) ℂ :=
        Matrix.mem_unitaryGroup_iff'.mpr hexp_unit
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hmem
    have hmul_eq : frobNormSq ((Bᴴ - 1) * NormedSpace.exp ((ξ : ℂ) • X)) = frobNormSq (B - 1) := by
      unfold frobNormSq frobInner
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
        Matrix.mul_assoc (Bᴴ - 1), hexp_unit2, Matrix.mul_one]
      have hct : (Bᴴ - 1) = (B - 1)ᴴ := by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
      rw [hct, Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
    have htri := hfrob_tri ((Bᴴ - 1) * NormedSpace.exp ((ξ : ℂ) • X)) (NormedSpace.exp ((ξ : ℂ) • X) - 1)
    rw [← hEsplit, hmul_eq] at htri
    have hBs : Real.sqrt (frobNormSq (B - 1)) < 1 / 4 := by
      rwa [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith
  -- Show `h'' ξ = 2 * frobNormSq X - 2 * frobInner Eᴴ (X * X) ≥ frobNormSq X`
  have hh''_eq : h'' ξ = 2 * frobNormSq X - 2 * frobInner Eᴴ (X * X) := by
    dsimp only [h'', E]
    have htr1 : (Bᴴ * (NormedSpace.exp ((ξ : ℂ) • X) * (X * X))).trace =
        ((Bᴴ * NormedSpace.exp ((ξ : ℂ) • X)) * (X * X)).trace := by
      rw [← Matrix.mul_assoc Bᴴ (NormedSpace.exp ((ξ : ℂ) • X)) (X * X)]
    have htr2 : ((Bᴴ * NormedSpace.exp ((ξ : ℂ) • X)) * (X * X)).trace =
        (X * X).trace + ((Bᴴ * NormedSpace.exp ((ξ : ℂ) • X) - 1) * (X * X)).trace := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]; ring
    have hXX : ((X * X).trace).re = -frobNormSq X := by
      unfold frobNormSq frobInner
      rw [hX_skew, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, neg_neg]
    have hE_inner : frobInner (Bᴴ * NormedSpace.exp ((ξ : ℂ) • X) - 1)ᴴ (X * X) =
        (((Bᴴ * NormedSpace.exp ((ξ : ℂ) • X) - 1) * (X * X)).trace).re := by
      unfold frobInner
      rw [Matrix.conjTranspose_conjTranspose]
    rw [htr1, htr2, Complex.add_re, hXX, ← hE_inner]
    ring
  have hE_ct : frobNormSq Eᴴ = frobNormSq E := by
    unfold frobNormSq frobInner
    rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
  have hXX_frob : Real.sqrt (frobNormSq (X * X)) ≤ frobNormSq X := by
    have hmul := frobNormSq_mul_le_go X X
    exact (Real.sqrt_le_sqrt hmul).trans_eq (Real.sqrt_mul_self (frobNormSq_nonneg_go X))
  have hcross : |frobInner Eᴴ (X * X)| ≤ (1 / 2 : ℝ) * frobNormSq X := by
    calc |frobInner Eᴴ (X * X)|
        ≤ Real.sqrt (frobNormSq Eᴴ) * Real.sqrt (frobNormSq (X * X)) := frobInner_abs_le_go _ _
      _ = Real.sqrt (frobNormSq E) * Real.sqrt (frobNormSq (X * X)) := by rw [hE_ct]
      _ ≤ (1 / 2 : ℝ) * frobNormSq X :=
          mul_le_mul hE_small.le hXX_frob (Real.sqrt_nonneg _) (by norm_num)
  have hfX_zero : frobNormSq X = 0 := by
    have hge : frobNormSq X ≤ h'' ξ := by
      rw [hh''_eq]
      linarith [le_abs_self (frobInner Eᴴ (X * X))]
    linarith [frobNormSq_nonneg_go X, hh''_zero]
  have hX_zero : X = 0 := (frobNormSq_eq_zero_iff X).mp hfX_zero
  rw [hX_zero, NormedSpace.exp_zero] at hX_exp
  have h1 : g₁⁻¹ * g₂ = 1 := M.ρ_faithful (by rw [hX_exp, map_one])
  exact inv_mul_eq_one.mp h1

/-! ### 5. Continuous Open-Tube Projection, Measurability & Concrete Kernel Wiring -/

/-- Open `δ`-tube around `ρ(G)` in `M_{repDim}(ℂ)`. -/
def matObsTube (M : PCMGroupRep) (δ : ℝ) : Set (Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :=
  {A | ∃ g : M.G, frobNormSq (A - M.ρ g) < δ ^ 2}

private lemma continuous_frobNormSq_go {N : ℕ} :
    Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => frobNormSq A) := by
  unfold frobNormSq frobInner
  have hct : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => Aᴴ) :=
    continuous_pi fun i => continuous_pi fun j =>
      continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
  have htr : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => A.trace) := by
    unfold Matrix.trace Matrix.diag
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
  exact Complex.continuous_re.comp (htr.comp (hct.matrix_mul continuous_id))

public lemma isOpen_matObsTube (M : PCMGroupRep) (δ : ℝ) : IsOpen (matObsTube M δ) := by
  have heq : matObsTube M δ =
      ⋃ g : M.G, {A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ | frobNormSq (A - M.ρ g) < δ ^ 2} := by
    ext A; simp [matObsTube]
  rw [heq]
  exact isOpen_iUnion fun g =>
    isOpen_lt (continuous_frobNormSq_go.comp (continuous_id.sub continuous_const)) continuous_const

public lemma exists_nearest_group_point (M : PCMGroupRep)
    (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    ∃ g₀ : M.G, ∀ g : M.G, frobNormSq (A - M.ρ g₀) ≤ frobNormSq (A - M.ρ g) := by
  have hcont : Continuous (fun g : M.G => frobNormSq (A - M.ρ g)) :=
    continuous_frobNormSq_go.comp (continuous_const.sub M.ρ_continuous)
  rcases isCompact_univ.exists_isMinOn ⟨(1 : M.G), Set.mem_univ _⟩ hcont.continuousOn with
    ⟨g₀, _, hg₀⟩
  exact ⟨g₀, fun g => hg₀ (Set.mem_univ g)⟩

/-- Nearest-point projection on the open tube `matObsTube M δ`, with fallback `1` outside. -/
noncomputable def generalTubeProj (M : PCMGroupRep) (δ : ℝ)
    (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : M.G := by
  classical
  exact if A ∈ matObsTube M δ then
    Classical.choose (exists_nearest_group_point M A)
  else
    1

public lemma generalTubeProj_nearest (M : PCMGroupRep) (δ : ℝ)
    (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hA : A ∈ matObsTube M δ) :
    ∀ g : M.G, frobNormSq (A - M.ρ (generalTubeProj M δ A)) ≤ frobNormSq (A - M.ρ g) := by
  classical
  unfold generalTubeProj
  simp only [hA, ↓reduceIte]
  exact Classical.choose_spec (exists_nearest_group_point M A)

/-- Continuity of `generalTubeProj M δ` on the open tube `matObsTube M δ`, proved via compact
filter cluster points (requiring no metrizability assumptions on `M.G`). -/
public lemma continuousOn_generalTubeProj (M : PCMGroupRep) (δ : ℝ)
    (huniq : ∀ (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ), A ∈ matObsTube M δ →
      ∀ g₁ g₂ : M.G,
        (∀ g : M.G, frobNormSq (A - M.ρ g₁) ≤ frobNormSq (A - M.ρ g)) →
        (∀ g : M.G, frobNormSq (A - M.ρ g₂) ≤ frobNormSq (A - M.ρ g)) →
        g₁ = g₂) :
    ContinuousOn (generalTubeProj M δ) (matObsTube M δ) := by
  intro A hA
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, tendsto_nhds]
  intro W hW hmemW
  by_contra hnot
  have hne : Filter.NeBot (𝓝 A ⊓ Filter.principal ((generalTubeProj M δ) ⁻¹' Wᶜ)) := by
    rw [Filter.inf_principal_neBot_iff]
    intro U hU
    by_contra hempty
    have hsub : U ⊆ (generalTubeProj M δ) ⁻¹' W := by
      intro x hx
      by_contra hnotW
      exact hempty ⟨x, hx, hnotW⟩
    exact hnot (Filter.mem_of_superset hU hsub)
  let l : Filter (Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :=
    𝓝 A ⊓ Filter.principal ((generalTubeProj M δ) ⁻¹' Wᶜ)
  have hl_ne : l.NeBot := hne
  rcases isCompact_univ.exists_clusterPt (f := Filter.map (generalTubeProj M δ) l)
      (Filter.le_principal_iff.mpr Filter.univ_mem) with ⟨gstar, _, hcl⟩
  -- `gstar ∈ Wᶜ` because `Wᶜ` is closed and `(map proj l)` is supported on `Wᶜ`
  have hgstar_notW : gstar ∉ W := by
    have hWc : Wᶜ ∈ Filter.map (generalTubeProj M δ) l := by
      rw [Filter.mem_map]
      exact Filter.mem_inf_of_right (Filter.mem_principal_self _)
    have hmem_cl : gstar ∈ closure Wᶜ := by
      rw [mem_closure_iff_clusterPt]
      exact hcl.mono (Filter.le_principal_iff.mpr hWc)
    rwa [hW.isClosed_compl.closure_eq] at hmem_cl
  -- `gstar` minimizes `g ↦ frobNormSq (A - M.ρ g)`!
  have hgstar_min : ∀ g : M.G, frobNormSq (A - M.ρ gstar) ≤ frobNormSq (A - M.ρ g) := by
    intro g
    let f : Matrix (Fin M.repDim) (Fin M.repDim) ℂ × M.G → ℝ :=
      fun p => frobNormSq (p.1 - M.ρ p.2) - frobNormSq (p.1 - M.ρ g)
    have hf_cont : Continuous f :=
      (continuous_frobNormSq_go.comp (continuous_fst.sub (M.ρ_continuous.comp continuous_snd))).sub
        (continuous_frobNormSq_go.comp (continuous_fst.sub continuous_const))
    -- Lift cluster point to `(A, gstar)` for `map (fun x => (x, proj x)) l`
    let F_pair : Filter (Matrix (Fin M.repDim) (Fin M.repDim) ℂ × M.G) :=
      Filter.map (fun x => (x, generalTubeProj M δ x)) l
    have hcl_pair : ClusterPt (A, gstar) F_pair := by
      rw [ClusterPt, nhds_prod_eq]
      -- From `hcl : (𝓝 gstar ⊓ map proj l).NeBot`, pull back to `l`!
      have hne_pull : Filter.NeBot (l ⊓ Filter.comap (generalTubeProj M δ) (𝓝 gstar)) := by
        rw [Filter.neBot_iff]
        intro hbot
        have hmap_bot : Filter.map (generalTubeProj M δ)
            (l ⊓ Filter.comap (generalTubeProj M δ) (𝓝 gstar)) = ⊥ := by rw [hbot, Filter.map_bot]
        rw [Filter.push_pull, inf_comm] at hmap_bot
        exact hcl.ne hmap_bot
      have hle_fst : l ⊓ Filter.comap (generalTubeProj M δ) (𝓝 gstar) ≤ 𝓝 A :=
        inf_le_left.trans inf_le_left
      have hmap_le : Filter.map (fun x => (x, generalTubeProj M δ x))
          (l ⊓ Filter.comap (generalTubeProj M δ) (𝓝 gstar)) ≤
          (𝓝 A ×ˢ 𝓝 gstar) ⊓ F_pair := by
        refine le_inf ?_ (Filter.map_mono inf_le_left)
        rw [Filter.map_le_iff_le_comap, Filter.comap_prod]
        refine le_inf ?_ inf_le_right
        change l ⊓ Filter.comap (generalTubeProj M δ) (𝓝 gstar) ≤ Filter.comap id (𝓝 A)
        rwa [Filter.comap_id]
      exact (hne_pull.map _).mono hmap_le
    have hnonpos : ∀ᶠ p in F_pair, f p ≤ 0 := by
      rw [Filter.eventually_map]
      have htube_mem : matObsTube M δ ∈ l :=
        Filter.mem_inf_of_left ((isOpen_matObsTube M δ).mem_nhds hA)
      exact Filter.eventually_of_mem htube_mem fun x hx =>
        sub_nonpos.mpr (generalTubeProj_nearest M δ x hx g)
    have hcl_f : ClusterPt (f (A, gstar)) (Filter.map f F_pair) :=
      hcl_pair.map hf_cont.continuousAt tendsto_map
    have hmem_Iic : Set.Iic (0 : ℝ) ∈ Filter.map f F_pair := by
      rwa [Filter.mem_map]
    have hle0 : f (A, gstar) ∈ closure (Set.Iic (0 : ℝ)) := by
      rw [mem_closure_iff_clusterPt]
      exact hcl_f.mono (Filter.le_principal_iff.mpr hmem_Iic)
    rw [isClosed_Iic.closure_eq] at hle0
    exact sub_nonpos.mp hle0
  have heq : gstar = generalTubeProj M δ A :=
    huniq A hA gstar (generalTubeProj M δ A) hgstar_min (generalTubeProj_nearest M δ A hA)
  exact hgstar_notW (heq ▸ hmemW)

/-- Exact Borel measurability of `generalTubeProj M δ` on all of `M_{repDim}(ℂ)`. -/
public lemma measurable_generalTubeProj (M : PCMGroupRep) (δ : ℝ)
    (huniq : ∀ (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ), A ∈ matObsTube M δ →
      ∀ g₁ g₂ : M.G,
        (∀ g : M.G, frobNormSq (A - M.ρ g₁) ≤ frobNormSq (A - M.ρ g)) →
        (∀ g : M.G, frobNormSq (A - M.ρ g₂) ≤ frobNormSq (A - M.ρ g)) →
        g₁ = g₂) :
    Measurable (generalTubeProj M δ) := by
  classical
  have hopen : IsOpen (matObsTube M δ) := isOpen_matObsTube M δ
  have hcont : ContinuousOn (generalTubeProj M δ) (matObsTube M δ) :=
    continuousOn_generalTubeProj M δ huniq
  intro s hs
  have hsplit : generalTubeProj M δ ⁻¹' s =
      (matObsTube M δ ∩ generalTubeProj M δ ⁻¹' s) ∪
      ((matObsTube M δ)ᶜ ∩ generalTubeProj M δ ⁻¹' s) := by
    ext A; by_cases h : A ∈ matObsTube M δ <;> simp [h]
  rw [hsplit]
  refine MeasurableSet.union ?_ ?_
  · have hcont_sub : Continuous (fun x : matObsTube M δ => generalTubeProj M δ x.1) :=
      continuousOn_iff_continuous_domRestrict.mp hcont
    have hmeas_sub : MeasurableSet ((fun x : matObsTube M δ => generalTubeProj M δ x.1) ⁻¹' s) :=
      hcont_sub.measurable hs
    have himg := (MeasurableEmbedding.subtype_coe hopen.measurableSet).measurableSet_image.mpr hmeas_sub
    have heq : Subtype.val '' ((fun x : matObsTube M δ => generalTubeProj M δ x.1) ⁻¹' s) =
        matObsTube M δ ∩ generalTubeProj M δ ⁻¹' s := by
      ext A
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Subtype.exists]
      constructor
      · rintro ⟨B, hB, hBs, rfl⟩; exact ⟨hB, hBs⟩
      · rintro ⟨hA, hAs⟩; exact ⟨A, hA, hAs, rfl⟩
    rwa [← heq]
  · by_cases h1 : (1 : M.G) ∈ s
    · have heq : (matObsTube M δ)ᶜ ∩ generalTubeProj M δ ⁻¹' s = (matObsTube M δ)ᶜ := by
        ext A
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage, and_iff_left_iff_imp]
        intro hnot
        unfold generalTubeProj; simp [hnot, h1]
      rw [heq]; exact hopen.measurableSet.compl
    · have heq : (matObsTube M δ)ᶜ ∩ generalTubeProj M δ ⁻¹' s = ∅ := by
        ext A
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hnot
        unfold generalTubeProj; simp [hnot, h1]
      rw [heq]; exact MeasurableSet.empty

/-- Chosen uniqueness tube radius `δ_uniq M hM > 0` extracted from
`exists_unique_nearest_tube_radius M hM` (a valid uniqueness radius; no maximality is claimed).
Any smaller observation radius `0 < δ_obs ≤ δ_uniq`
(for example `δ_obs ≤ δ_uniq / 2` so that the nearest-point projection is already unique on the
wider `2 δ_obs`-tube while the kernel switches to the tagged branch at `δ_obs`, `v1.tex:847–852`)
inherits uniqueness, measurability, and agreement of `generalTubeProj` inside `matObsTube M δ_obs`. -/
noncomputable def generalTubeMaxRadius (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) : ℝ :=
  Classical.choose (exists_unique_nearest_tube_radius M hM)

public lemma generalTubeMaxRadius_pos (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) :
    0 < generalTubeMaxRadius M hM :=
  (Classical.choose_spec (exists_unique_nearest_tube_radius M hM)).1

public lemma generalTubeProj_agree_of_le (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (h12 : δ₁ ≤ δ₂) (h2 : δ₂ ≤ generalTubeMaxRadius M hM)
    (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hA : A ∈ matObsTube M δ₁) :
    generalTubeProj M δ₁ A = generalTubeProj M δ₂ A := by
  have hspec := (Classical.choose_spec (exists_unique_nearest_tube_radius M hM)).2
  have hA2 : A ∈ matObsTube M δ₂ := by
    rcases hA with ⟨g, hg⟩
    exact ⟨g, lt_of_lt_of_le hg (pow_le_pow_left₀ hδ₁.le h12 2)⟩
  have hAmax : A ∈ matObsTube M (generalTubeMaxRadius M hM) := by
    rcases hA2 with ⟨g, hg⟩
    exact ⟨g, lt_of_lt_of_le hg (pow_le_pow_left₀ (lt_of_lt_of_le hδ₁ h12).le h2 2)⟩
  exact hspec A hAmax _ _ (generalTubeProj_nearest M δ₁ A hA) (generalTubeProj_nearest M δ₂ A hA2)

/-- General-model `GroupObsSpec M L` parameterized by BOTH any valid block weights `b_wt` AND
any adjustable observation radius `0 < δ_obs ≤ generalTubeMaxRadius M hM` (e.g. `δ_obs = δ_max / 2`
for a wider `2 δ_obs`-tube projection agreeing with `δ_obs` inside the tag-switch radius,
`v1.tex:847–852`). -/
noncomputable def generalGroupObsSpecOfWeightsAndRadius (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M) (L : ℕ)
    (δ_obs : ℝ) (hδ_pos : 0 < δ_obs) (hδ_le : δ_obs ≤ generalTubeMaxRadius M hM)
    (b_wt : (Fin L × Fin L) → ℝ)
    (hb_nonneg : ∀ p, 0 ≤ b_wt p) (hb_sum : ∑ p : Fin L × Fin L, b_wt p = 1)
    (C_wt : ℝ) (hC_wt_pos : 0 < C_wt) (hb_upper : ∀ p, b_wt p ≤ C_wt / (L : ℝ) ^ 2) :
    GroupObsSpec M L :=
  have hspec := (Classical.choose_spec (exists_unique_nearest_tube_radius M hM)).2
  { b_wt := b_wt
    hb_nonneg := hb_nonneg
    hb_sum := hb_sum
    C_wt := C_wt
    hC_wt_pos := hC_wt_pos
    hb_upper := hb_upper
    δ := δ_obs
    hδ_pos := hδ_pos
    proj := generalTubeProj M δ_obs
    proj_nearest := fun A hA => generalTubeProj_nearest M δ_obs A hA
    proj_unique := fun A hA g₁ g₂ hg₁ hg₂ => by
      rcases hA with ⟨g₀, hg₀⟩
      exact hspec A ⟨g₀, lt_of_lt_of_le hg₀ (pow_le_pow_left₀ hδ_pos.le hδ_le 2)⟩ g₁ g₂ hg₁ hg₂ }

public theorem generalGroupObsSpecOfWeightsAndRadius_proj_meas (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M) (L : ℕ)
    (δ_obs : ℝ) (hδ_pos : 0 < δ_obs) (hδ_le : δ_obs ≤ generalTubeMaxRadius M hM)
    (b_wt : (Fin L × Fin L) → ℝ)
    (hb_nonneg : ∀ p, 0 ≤ b_wt p) (hb_sum : ∑ p : Fin L × Fin L, b_wt p = 1)
    (C_wt : ℝ) (hC_wt_pos : 0 < C_wt) (hb_upper : ∀ p, b_wt p ≤ C_wt / (L : ℝ) ^ 2) :
    let spec := generalGroupObsSpecOfWeightsAndRadius M hM L δ_obs hδ_pos hδ_le
      b_wt hb_nonneg hb_sum C_wt hC_wt_pos hb_upper
    Measurable (fun cfg : (Fin L × Fin L) → M.G => spec.proj (blockMatrixMean M spec cfg)) := by
  intro spec
  have hspec := (Classical.choose_spec (exists_unique_nearest_tube_radius M hM)).2
  have hproj_m : Measurable (generalTubeProj M δ_obs) :=
    measurable_generalTubeProj M δ_obs fun A hA g₁ g₂ hg₁ hg₂ => by
      rcases hA with ⟨g₀, hg₀⟩
      exact hspec A ⟨g₀, lt_of_lt_of_le hg₀ (pow_le_pow_left₀ hδ_pos.le hδ_le 2)⟩ g₁ g₂ hg₁ hg₂
  have hmean_cont : Continuous (blockMatrixMean M spec) := by
    unfold blockMatrixMean
    exact continuous_finsetSum _ fun p _ =>
      (M.ρ_continuous.comp (continuous_apply p)).const_smul (spec.b_wt p : ℂ)
  exact hproj_m.comp hmean_cont.measurable

/-- General-model `GroupObsSpec M L` parameterized by ANY valid normalized block weights
`b_wt : Fin L × Fin L → ℝ` (`0 ≤ b_wt`, `∑ b_wt = 1`, `b_wt p ≤ C_wt / L²`) at default radius
`generalTubeMaxRadius M hM / 2` (so the nearest-point projection is unique on the wider
`2 δ`-tube `generalTubeMaxRadius M hM`). -/
noncomputable def generalGroupObsSpecOfWeights (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (L : ℕ) (b_wt : (Fin L × Fin L) → ℝ)
    (hb_nonneg : ∀ p, 0 ≤ b_wt p) (hb_sum : ∑ p : Fin L × Fin L, b_wt p = 1)
    (C_wt : ℝ) (hC_wt_pos : 0 < C_wt) (hb_upper : ∀ p, b_wt p ≤ C_wt / (L : ℝ) ^ 2) :
    GroupObsSpec M L :=
  generalGroupObsSpecOfWeightsAndRadius M hM L
    (generalTubeMaxRadius M hM / 2)
    (half_pos (generalTubeMaxRadius_pos M hM))
    (by linarith [generalTubeMaxRadius_pos M hM])
    b_wt hb_nonneg hb_sum C_wt hC_wt_pos hb_upper

/-- Exact Borel measurability of `cfg ↦ spec.proj (blockMatrixMean M spec cfg)` for
`generalGroupObsSpecOfWeights` with ANY valid block weights `b_wt`. -/
public theorem generalGroupObsSpecOfWeights_proj_meas (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M) (L : ℕ)
    (b_wt : (Fin L × Fin L) → ℝ)
    (hb_nonneg : ∀ p, 0 ≤ b_wt p) (hb_sum : ∑ p : Fin L × Fin L, b_wt p = 1)
    (C_wt : ℝ) (hC_wt_pos : 0 < C_wt) (hb_upper : ∀ p, b_wt p ≤ C_wt / (L : ℝ) ^ 2) :
    let spec := generalGroupObsSpecOfWeights M hM L b_wt hb_nonneg hb_sum C_wt hC_wt_pos hb_upper
    Measurable (fun cfg : (Fin L × Fin L) → M.G => spec.proj (blockMatrixMean M spec cfg)) :=
  generalGroupObsSpecOfWeightsAndRadius_proj_meas M hM L
    (generalTubeMaxRadius M hM / 2)
    (half_pos (generalTubeMaxRadius_pos M hM))
    (by linarith [generalTubeMaxRadius_pos M hM])
    b_wt hb_nonneg hb_sum C_wt hC_wt_pos hb_upper

/-- Concrete one-step torus block-observation Markov kernel for ANY eligible `M` and ANY valid
block weights `b_wt`. -/
noncomputable def generalOneStepTorusObsKernelOfWeights (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M) (L : ℕ) [NeZero L]
    (b_wt : (Fin L × Fin L) → ℝ)
    (hb_nonneg : ∀ p, 0 ≤ b_wt p) (hb_sum : ∑ p : Fin L × Fin L, b_wt p = 1)
    (C_wt : ℝ) (hC_wt_pos : 0 < C_wt) (hb_upper : ∀ p, b_wt p ≤ C_wt / (L : ℝ) ^ 2)
    (m : ℕ) [NeZero m] (b : ℝ) : Kernel (TorusConfig M (m * L)) (TorusConfig M m) :=
  oneStepTorusObsKernel M
    (generalGroupObsSpecOfWeights M hM L b_wt hb_nonneg hb_sum C_wt hC_wt_pos hb_upper)
    (generalGroupObsSpecOfWeights_proj_meas M hM L b_wt hb_nonneg hb_sum C_wt hC_wt_pos hb_upper)
    m b

/-- Concrete `N`-step ancestral block Markov kernel for ANY eligible `M` and ANY valid block
weights `b_wt`, along any running coupling history `bSeq : ℕ → ℝ`. -/
noncomputable def generalAncestralBlockKernelOfWeights (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M) (L : ℕ) [NeZero L]
    (b_wt : (Fin L × Fin L) → ℝ)
    (hb_nonneg : ∀ p, 0 ≤ b_wt p) (hb_sum : ∑ p : Fin L × Fin L, b_wt p = 1)
    (C_wt : ℝ) (hC_wt_pos : 0 < C_wt) (hb_upper : ∀ p, b_wt p ≤ C_wt / (L : ℝ) ^ 2)
    (bSeq : ℕ → ℝ) (N : ℕ) : Kernel (AncestralSite L N → M.G) M.G :=
  ancestralBlockKernel M
    (generalGroupObsSpecOfWeights M hM L b_wt hb_nonneg hb_sum C_wt hC_wt_pos hb_upper)
    (generalGroupObsSpecOfWeights_proj_meas M hM L b_wt hb_nonneg hb_sum C_wt hC_wt_pos hb_upper)
    bSeq N

/-- Exact `G_eff`-equivariance of `generalAncestralBlockKernelOfWeights` for ANY valid block
weights `b_wt`. -/
public theorem generalAncestralBlockKernelOfWeights_geff_equivariant (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M) (L : ℕ) [NeZero L]
    (b_wt : (Fin L × Fin L) → ℝ)
    (hb_nonneg : ∀ p, 0 ≤ b_wt p) (hb_sum : ∑ p : Fin L × Fin L, b_wt p = 1)
    (C_wt : ℝ) (hC_wt_pos : 0 < C_wt) (hb_upper : ∀ p, b_wt p ≤ C_wt / (L : ℝ) ^ 2)
    (bSeq : ℕ → ℝ) (N : ℕ) (q : EffectiveGroup M.G) (g : C(M.G, ℂ))
    (cfg : AncestralSite L N → M.G) :
    ∫ v, g (effectiveAct q v) ∂(generalAncestralBlockKernelOfWeights M hM L b_wt hb_nonneg hb_sum
      C_wt hC_wt_pos hb_upper bSeq N cfg) =
      ∫ v, g v ∂(generalAncestralBlockKernelOfWeights M hM L b_wt hb_nonneg hb_sum
        C_wt hC_wt_pos hb_upper bSeq N (fun p => effectiveAct q (cfg p))) :=
  ancestralBlockKernel_geff_equivariant M
    (generalGroupObsSpecOfWeights M hM L b_wt hb_nonneg hb_sum C_wt hC_wt_pos hb_upper)
    (generalGroupObsSpecOfWeights_proj_meas M hM L b_wt hb_nonneg hb_sum C_wt hC_wt_pos hb_upper)
    bSeq N q g cfg

/-- Exact two-site edge marginal factorization for ANY eligible `M` and ANY valid block weights
`b_wt`, discharging `BlockClosureExternalInputs.iterated_block_edge_marginal` verbatim. -/
public theorem general_iterated_block_edge_marginal_of_weights (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M) (L : ℕ) [NeZero L]
    (b_wt : (Fin L × Fin L) → ℝ)
    (hb_nonneg : ∀ p, 0 ≤ b_wt p) (hb_sum : ∑ p : Fin L × Fin L, b_wt p = 1)
    (C_wt : ℝ) (hC_wt_pos : 0 < C_wt) (hb_upper : ∀ p, b_wt p ≤ C_wt / (L : ℝ) ^ 2)
    (m : ℕ) [NeZero m] (bSeq : ℕ → ℝ) (N : ℕ)
    (μ : Measure (LatticeConfig M.G)) [IsProbabilityMeasure μ]
    (dir : CoordDir) (htrans : IsTranslationInvariant M μ)
    (x : TorusSite m)
    (hnowrap : match dir with
      | .time => x.1.val + 1 < m
      | .space => x.2.val + 1 < m)
    (φ : M.G → M.G → ℝ) (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_bdd : ∃ C, ∀ u v, |φ u v| ≤ C) :
    let step := match dir with | .time => stepX m | .space => stepY m
    let ox : ℤ := match dir with | .time => (L ^ N : ℤ) | .space => 0
    let oy : ℤ := match dir with | .time => 0 | .space => (L ^ N : ℤ)
    (∫ V, φ (V x) (V (x + step)) ∂(
        (squareMarginal M (torusDim m L N) μ).bind
          (iterateBlockKernelsTraj L
            (generalOneStepTorusObsKernelOfWeights M hM L b_wt hb_nonneg hb_sum C_wt hC_wt_pos hb_upper)
            m (fun r => bSeq (N - 1 - r)) N))) =
    ∫ ω, (∫ u, ∫ v, φ u v
      ∂(generalAncestralBlockKernelOfWeights M hM L b_wt hb_nonneg hb_sum C_wt hC_wt_pos hb_upper
        bSeq N (readAncestralBlock L N ox oy ω))
      ∂(generalAncestralBlockKernelOfWeights M hM L b_wt hb_nonneg hb_sum C_wt hC_wt_pos hb_upper
        bSeq N (readAncestralBlock L N 0 0 ω))) ∂μ :=
  iterated_block_edge_marginal_concrete M
    (generalGroupObsSpecOfWeights M hM L b_wt hb_nonneg hb_sum C_wt hC_wt_pos hb_upper)
    (generalGroupObsSpecOfWeights_proj_meas M hM L b_wt hb_nonneg hb_sum C_wt hC_wt_pos hb_upper)
    m bSeq N μ dir htrans x hnowrap φ hφ_meas hφ_bdd

/-- Explicit parabolic centered-weight instantiation of `generalGroupObsSpecOfWeights` for every
eligible `M` and every `L ≥ 2` (non-vacuity witness with vanishing first moment; for `SharpO4`
Lemma A.1 Fourier-alias decay, supply a compactly supported `C^∞` `L / 5` bump to
`generalGroupObsSpecOfWeights` at sufficiently large dyadic `L`). -/
noncomputable def generalGroupObsSpec (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (L : ℕ) (hL : 2 ≤ L) : GroupObsSpec M L :=
  generalGroupObsSpecOfWeights M hM L (centeredBumpWeight L)
    (centeredBumpWeight_nonneg L) (centeredBumpWeight_sum (by omega))
    (9 / 4) (by norm_num) (centeredBumpWeight_upper (by omega))

/-- Vanishing first moments and reflection symmetry of `generalGroupObsSpec`'s block weights
(`SharpO4 §4 p. 34`). -/
public theorem generalGroupObsSpec_centered_moments (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M) (L : ℕ) (hL : 2 ≤ L) :
    (∀ p, (generalGroupObsSpec M hM L hL).b_wt (Fin.rev p.1, p.2) =
      (generalGroupObsSpec M hM L hL).b_wt p) ∧
    (∀ p, (generalGroupObsSpec M hM L hL).b_wt (p.1, Fin.rev p.2) =
      (generalGroupObsSpec M hM L hL).b_wt p) ∧
    (∑ p : Fin L × Fin L,
      (generalGroupObsSpec M hM L hL).b_wt p * ((p.1.val : ℝ) - ((L : ℝ) - 1) / 2) = 0) ∧
    (∑ p : Fin L × Fin L,
      (generalGroupObsSpec M hM L hL).b_wt p * ((p.2.val : ℝ) - ((L : ℝ) - 1) / 2) = 0) :=
  ⟨centeredBumpWeight_symm_fst L, centeredBumpWeight_symm_snd L,
   centeredBumpWeight_first_moment_fst L, centeredBumpWeight_first_moment_snd L⟩

/-- Exact Borel measurability of `cfg ↦ spec.proj (blockMatrixMean M spec cfg)` for
`generalGroupObsSpec M hM L hL`, discharging the `hproj_meas` premise of `TorusBlockKernels`,
`AncestralBlockKernels`, and `TorusEdgeFactorization` for EVERY eligible `M` and `L ≥ 2`. -/
public theorem generalGroupObsSpec_proj_meas (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M) (L : ℕ) (hL : 2 ≤ L) :
    Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      (generalGroupObsSpec M hM L hL).proj
        (blockMatrixMean M (generalGroupObsSpec M hM L hL) cfg)) :=
  generalGroupObsSpecOfWeights_proj_meas M hM L (centeredBumpWeight L)
    (centeredBumpWeight_nonneg L) (centeredBumpWeight_sum (by omega))
    (9 / 4) (by norm_num) (centeredBumpWeight_upper (by omega))

/-- Concrete one-step torus block-observation Markov kernel for EVERY eligible `M` and `L ≥ 2`. -/
noncomputable def generalOneStepTorusObsKernel (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M) (L : ℕ) (hL : 2 ≤ L) [NeZero L]
    (m : ℕ) [NeZero m] (b : ℝ) : Kernel (TorusConfig M (m * L)) (TorusConfig M m) :=
  oneStepTorusObsKernel M (generalGroupObsSpec M hM L hL)
    (generalGroupObsSpec_proj_meas M hM L hL) m b

public instance generalOneStepTorusObsKernel_isMarkov (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M) (L : ℕ) (hL : 2 ≤ L) [NeZero L]
    (m : ℕ) [NeZero m] (b : ℝ) :
    IsMarkovKernel (generalOneStepTorusObsKernel M hM L hL m b) :=
  oneStepTorusObsKernel_isMarkov M (generalGroupObsSpec M hM L hL)
    (generalGroupObsSpec_proj_meas M hM L hL) m b

/-- Concrete `N`-step ancestral block Markov kernel for EVERY eligible `M` and `L ≥ 2` along
any running coupling history `bSeq : ℕ → ℝ`. -/
noncomputable def generalAncestralBlockKernel (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M) (L : ℕ) (hL : 2 ≤ L) [NeZero L]
    (bSeq : ℕ → ℝ) (N : ℕ) : Kernel (AncestralSite L N → M.G) M.G :=
  ancestralBlockKernel M (generalGroupObsSpec M hM L hL)
    (generalGroupObsSpec_proj_meas M hM L hL) bSeq N

public instance generalAncestralBlockKernel_isMarkov (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M) (L : ℕ) (hL : 2 ≤ L) [NeZero L]
    (bSeq : ℕ → ℝ) (N : ℕ) :
    IsMarkovKernel (generalAncestralBlockKernel M hM L hL bSeq N) :=
  ancestralBlockKernel_isMarkov M (generalGroupObsSpec M hM L hL)
    (generalGroupObsSpec_proj_meas M hM L hL) bSeq N

/-- Exact `G_eff`-equivariance of `generalAncestralBlockKernel` (discharging
`BlockClosureExternalInputs.ancestral_geff_equivariant` for every eligible `M` and `L ≥ 2`). -/
public theorem generalAncestralBlockKernel_geff_equivariant (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M) (L : ℕ) (hL : 2 ≤ L) [NeZero L]
    (bSeq : ℕ → ℝ) (N : ℕ) (q : EffectiveGroup M.G) (g : C(M.G, ℂ))
    (cfg : AncestralSite L N → M.G) :
    ∫ v, g (effectiveAct q v) ∂(generalAncestralBlockKernel M hM L hL bSeq N cfg) =
      ∫ v, g v ∂(generalAncestralBlockKernel M hM L hL bSeq N (fun p => effectiveAct q (cfg p))) :=
  ancestralBlockKernel_geff_equivariant M (generalGroupObsSpec M hM L hL)
    (generalGroupObsSpec_proj_meas M hM L hL) bSeq N q g cfg

/-- Exact two-site edge marginal factorization of the `N`-step iterated torus block kernel
for EVERY eligible `M`, EVERY `L ≥ 2`, EVERY running coupling history `bSeq : ℕ → ℝ`, and EVERY
translation-invariant probability measure `μ` (discharging
`BlockClosureExternalInputs.iterated_block_edge_marginal` verbatim). -/
public theorem general_iterated_block_edge_marginal (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M) (L : ℕ) (hL : 2 ≤ L) [NeZero L]
    (m : ℕ) [NeZero m] (bSeq : ℕ → ℝ) (N : ℕ)
    (μ : Measure (LatticeConfig M.G)) [IsProbabilityMeasure μ]
    (dir : CoordDir) (htrans : IsTranslationInvariant M μ)
    (x : TorusSite m)
    (hnowrap : match dir with
      | .time => x.1.val + 1 < m
      | .space => x.2.val + 1 < m)
    (φ : M.G → M.G → ℝ) (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_bdd : ∃ C, ∀ u v, |φ u v| ≤ C) :
    let step := match dir with | .time => stepX m | .space => stepY m
    let ox : ℤ := match dir with | .time => (L ^ N : ℤ) | .space => 0
    let oy : ℤ := match dir with | .time => 0 | .space => (L ^ N : ℤ)
    (∫ V, φ (V x) (V (x + step)) ∂(
        (squareMarginal M (torusDim m L N) μ).bind
          (iterateBlockKernelsTraj L (generalOneStepTorusObsKernel M hM L hL) m
            (fun r => bSeq (N - 1 - r)) N))) =
    ∫ ω, (∫ u, ∫ v, φ u v
      ∂(generalAncestralBlockKernel M hM L hL bSeq N (readAncestralBlock L N ox oy ω))
      ∂(generalAncestralBlockKernel M hM L hL bSeq N (readAncestralBlock L N 0 0 ω))) ∂μ :=
  iterated_block_edge_marginal_concrete M (generalGroupObsSpec M hM L hL)
    (generalGroupObsSpec_proj_meas M hM L hL) m bSeq N μ dir htrans x hnowrap φ hφ_meas hφ_bdd

end PCMMassGap
