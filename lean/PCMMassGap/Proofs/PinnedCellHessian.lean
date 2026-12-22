-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SimpleModelBasis
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs

/-!
# Concrete Pinned-Cell Hessian & Base Stiffness Bounds (§2.1, `[Liu, §§4, 6]`)

Proves directly in Lean that for every eligible `IsSimpleNonAbelianModel M`, every `β > 0`, and
every `R ≥ 1`, the set of concrete pinned-cell Hessians (`Defs/ExternalInputs.lean`) is nonempty
and bounded above by `β`, giving both `0 ≤ concretePinnedHessianSup M β R` and
`concretePinnedHessianSup M β R ≤ β` (in particular at `R = 1`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-! ### Elementary Frobenius & Matrix Contact Bounds -/

private lemma frobInner_comm_local {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A B = frobInner B A := by
  unfold frobInner
  have h : ((Aᴴ * B).trace) = star ((Bᴴ * A).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [h, Complex.star_def, Complex.conj_re]

private lemma frobInner_add_left_local {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  unfold frobInner
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]

private lemma frobInner_smul_left_local {N : ℕ} (t : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner ((t : ℂ) • A) B = t * frobInner A B := by
  unfold frobInner
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, Complex.star_def,
    Complex.conj_ofReal, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma frobNormSq_nonneg_local {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ frobNormSq A := by
  unfold frobNormSq frobInner
  rw [Matrix.trace, Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_nonneg
  intro k _
  simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (A k i).re, sq_nonneg (A k i).im]

private lemma frobInner_cauchy_schwarz {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    |frobInner A B| ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by
  have hdisc : ∀ t : ℝ, 0 ≤ frobNormSq ((t : ℂ) • A + B) := fun t => frobNormSq_nonneg_local _
  have hexp : ∀ t : ℝ,
      frobNormSq ((t : ℂ) • A + B) =
        frobNormSq A * t ^ 2 + 2 * frobInner A B * t + frobNormSq B := by
    intro t
    unfold frobNormSq
    rw [frobInner_add_left_local, frobInner_comm_local _ ((t : ℂ) • A + B),
      frobInner_add_left_local, frobInner_comm_local B ((t : ℂ) • A + B),
      frobInner_add_left_local, frobInner_smul_left_local,
      frobInner_comm_local _ ((t : ℂ) • A), frobInner_smul_left_local,
      frobInner_comm_local B ((t : ℂ) • A), frobInner_smul_left_local]
    ring
  have hsq : frobInner A B ^ 2 ≤ frobNormSq A * frobNormSq B := by
    by_cases hA : frobNormSq A = 0
    · have hlin : ∀ t : ℝ, 0 ≤ 2 * frobInner A B * t + frobNormSq B := by
        intro t
        have := hdisc t
        rw [hexp t, hA] at this
        linarith
      have hzero : frobInner A B = 0 := by
        by_contra hne
        have h1 := hlin (-(frobNormSq B + 1) / (2 * frobInner A B))
        have h2 : 2 * frobInner A B * (-(frobNormSq B + 1) / (2 * frobInner A B)) =
            -(frobNormSq B + 1) := by
          field_simp [hne]
        linarith
      rw [hzero, hA]; norm_num
    · have hApos : 0 < frobNormSq A := lt_of_le_of_ne (frobNormSq_nonneg_local A) (Ne.symm hA)
      have hmin := hdisc (-frobInner A B / frobNormSq A)
      rw [hexp] at hmin
      have hrew : frobNormSq A * (-frobInner A B / frobNormSq A) ^ 2 +
          2 * frobInner A B * (-frobInner A B / frobNormSq A) + frobNormSq B =
          (frobNormSq A * frobNormSq B - frobInner A B ^ 2) / frobNormSq A := by
        field_simp [hApos.ne']
        ring
      rw [hrew] at hmin
      have hnum : 0 ≤ frobNormSq A * frobNormSq B - frobInner A B ^ 2 := by
        have := mul_nonneg hmin hApos.le
        rwa [div_mul_cancel₀ _ hApos.ne'] at this
      linarith
  have hsqrt : |frobInner A B| ≤ Real.sqrt (frobNormSq A * frobNormSq B) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_mul (frobNormSq_nonneg_local A)] at hsqrt

private lemma frobNormSq_mul_unitary {N : ℕ}
    (A U : Matrix (Fin N) (Fin N) ℂ) (hU : Uᴴ * U = 1) :
    frobNormSq (A * U) = frobNormSq A := by
  have hUmem : U ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    Matrix.mem_unitaryGroup_iff'.mpr hU
  have hUU : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hUmem
  unfold frobNormSq frobInner
  have htr : ((A * U)ᴴ * (A * U)).trace = (Aᴴ * A).trace := by
    calc ((A * U)ᴴ * (A * U)).trace
        = (Uᴴ * (Aᴴ * A * U)).trace := by
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = ((Aᴴ * A * U) * Uᴴ).trace := Matrix.trace_mul_comm _ _
      _ = (Aᴴ * A * (U * Uᴴ)).trace := by rw [Matrix.mul_assoc]
      _ = (Aᴴ * A).trace := by rw [hUU, Matrix.mul_one]
  rw [htr]

/-- Exact unitary contact bound: for skew-Hermitian `A` (`Aᴴ = -A`) and unitary `U, V`,
`|Re Tr(Uᴴ A² V)| ≤ ‖A‖_HS²` (`§2.1`, `κ₂ = 1`). -/
public lemma abs_re_trace_contact_le {N : ℕ}
    (A U V : Matrix (Fin N) (Fin N) ℂ)
    (hA : Aᴴ = -A) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    |(Uᴴ * (A * A) * V).trace.re| ≤ frobNormSq A := by
  have hident : (Uᴴ * (A * A) * V).trace.re = -frobInner (A * U) (A * V) := by
    unfold frobInner
    have hmat : (A * U)ᴴ * (A * V) = -(Uᴴ * (A * A) * V) := by
      rw [Matrix.conjTranspose_mul, hA, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc A A V, ← Matrix.mul_assoc Uᴴ]
    rw [hmat, Matrix.trace_neg, Complex.neg_re, neg_neg]
  rw [hident, abs_neg]
  calc |frobInner (A * U) (A * V)|
      ≤ Real.sqrt (frobNormSq (A * U)) * Real.sqrt (frobNormSq (A * V)) :=
        frobInner_cauchy_schwarz (A * U) (A * V)
    _ = Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq A) := by
        rw [frobNormSq_mul_unitary A U hU, frobNormSq_mul_unitary A V hV]
    _ = frobNormSq A := Real.mul_self_sqrt (frobNormSq_nonneg_local A)

/-! ### Exact Edge Weight Sums `∑ w_e = R²` -/

private lemma sum_boundary_halved_Icc (R : ℕ) (hR : 1 ≤ R) :
    ∑ y ∈ Finset.Icc (0 : ℤ) (R : ℤ),
      (if y = 0 ∨ y = (R : ℤ) then (1 / 2 : ℝ) else 1) = (R : ℝ) := by
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) (R : ℤ) := by simp
  have hR_mem : (R : ℤ) ∈ Finset.Icc (0 : ℤ) (R : ℤ) := by simp
  have h0neR : (0 : ℤ) ≠ (R : ℤ) := by omega
  have hRnat : R ≠ 0 := by omega
  have hsplit : ∑ y ∈ Finset.Icc (0 : ℤ) (R : ℤ),
      (if y = 0 ∨ y = (R : ℤ) then (1 / 2 : ℝ) else 1) =
    ∑ y ∈ Finset.Icc (0 : ℤ) (R : ℤ),
      ((1 : ℝ) - (if y = 0 then (1 / 2 : ℝ) else 0) - (if y = (R : ℤ) then (1 / 2 : ℝ) else 0)) := by
    refine Finset.sum_congr rfl ?_
    intro y _
    by_cases hy0 : y = 0
    · subst hy0; simp [h0neR]; ring
    · by_cases hyR : y = (R : ℤ)
      · subst hyR; simp [hRnat]; ring
      · simp [hy0, hyR]
  rw [hsplit, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [h0_mem, hR_mem, ↓reduceIte]
  have hcard : (Finset.Icc (0 : ℤ) (R : ℤ)).card = R + 1 := by
    rw [Int.card_Icc]
    omega
  rw [hcard]
  push_cast
  ring

private lemma sum_horizEdgeWeight (R : ℕ) (hR : 1 ≤ R) :
    ∑ p ∈ cellHorizEdges R, horizEdgeWeight R p = (R : ℝ) ^ 2 := by
  unfold cellHorizEdges horizEdgeWeight
  rw [Finset.sum_product]
  have h1 : (∑ x ∈ Finset.Ico (0 : ℤ) (R : ℤ),
      ∑ y ∈ Finset.Icc (0 : ℤ) (R : ℤ),
        (if (x, y).2 = 0 ∨ (x, y).2 = (R : ℤ) then (1 / 2 : ℝ) else 1)) =
      ∑ _x ∈ Finset.Ico (0 : ℤ) (R : ℤ), (R : ℝ) :=
    Finset.sum_congr rfl fun _ _ => sum_boundary_halved_Icc R hR
  rw [h1, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.Ico (0 : ℤ) (R : ℤ)).card = R := by
    rw [Int.card_Ico]; omega
  rw [hcard]
  ring

private lemma sum_vertEdgeWeight (R : ℕ) (hR : 1 ≤ R) :
    ∑ p ∈ cellVertEdges R, vertEdgeWeight R p = (R : ℝ) ^ 2 := by
  unfold cellVertEdges vertEdgeWeight
  rw [Finset.sum_product]
  have h1 : (∑ x ∈ Finset.Icc (0 : ℤ) (R : ℤ),
      ∑ _y ∈ Finset.Ico (0 : ℤ) (R : ℤ),
        (if (x, _y).1 = 0 ∨ (x, _y).1 = (R : ℤ) then (1 / 2 : ℝ) else 1)) =
      ∑ x ∈ Finset.Icc (0 : ℤ) (R : ℤ),
        (R : ℝ) * (if x = 0 ∨ x = (R : ℤ) then (1 / 2 : ℝ) else 1) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    change (∑ _y ∈ Finset.Ico (0 : ℤ) (R : ℤ),
      if x = 0 ∨ x = (R : ℤ) then (1 / 2 : ℝ) else 1) = _
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.Ico (0 : ℤ) (R : ℤ)).card = R := by
      rw [Int.card_Ico]; omega
    rw [hcard]
  rw [h1, ← Finset.mul_sum, sum_boundary_halved_Icc R hR]
  ring

private lemma horizEdgeWeight_nonneg (R : ℕ) (p : LatticeSite) :
    0 ≤ horizEdgeWeight R p := by
  unfold horizEdgeWeight
  split_ifs <;> norm_num

private lemma vertEdgeWeight_nonneg (R : ℕ) (p : LatticeSite) :
    0 ≤ vertEdgeWeight R p := by
  unfold vertEdgeWeight
  split_ifs <;> norm_num

/-! ### Pointwise Contact Bound & Pinned-Cell Integrability -/

private lemma pinnedCellContact_le_beta (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β)
    {R : ℕ} (hR : 1 ≤ R) (C : PinnedCellData M β R)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA₁ : A₁ᴴ = -A₁) (hA₂ : A₂ᴴ = -A₂)
    (hunit : frobNormSq A₁ + frobNormSq A₂ = 1) (ω : LatticeConfig M.G) :
    pinnedCellContact M C A₁ A₂ ω ≤ β := by
  unfold pinnedCellContact
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hR)
  have hR2pos : (0 : ℝ) < (R : ℝ) ^ 2 := sq_pos_of_pos hRpos
  have hsum1 :
      |∑ p ∈ cellHorizEdges R,
        horizEdgeWeight R p * C.horizCoupling p *
          ((M.ρ (ω p))ᴴ * (A₁ * A₁) * M.ρ (ω (p.1 + 1, p.2))).trace.re| ≤
      (R : ℝ) ^ 2 * β * frobNormSq A₁ := by
    calc |∑ p ∈ cellHorizEdges R,
            horizEdgeWeight R p * C.horizCoupling p *
              ((M.ρ (ω p))ᴴ * (A₁ * A₁) * M.ρ (ω (p.1 + 1, p.2))).trace.re|
        ≤ ∑ p ∈ cellHorizEdges R,
            |horizEdgeWeight R p * C.horizCoupling p *
              ((M.ρ (ω p))ᴴ * (A₁ * A₁) * M.ρ (ω (p.1 + 1, p.2))).trace.re| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * β * frobNormSq A₁ := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (horizEdgeWeight_nonneg R p)]
          have hc := C.horiz_bound p
          have htr := abs_re_trace_contact_le A₁ (M.ρ (ω p)) (M.ρ (ω (p.1 + 1, p.2)))
            hA₁ (M.ρ_unitary _) (M.ρ_unitary _)
          have h1 : |C.horizCoupling p| *
              |((M.ρ (ω p))ᴴ * (A₁ * A₁) * M.ρ (ω (p.1 + 1, p.2))).trace.re| ≤
              β * frobNormSq A₁ :=
            mul_le_mul hc htr (abs_nonneg _) hβ
          have h2 := mul_le_mul_of_nonneg_left h1 (horizEdgeWeight_nonneg R p)
          linarith
      _ = (∑ p ∈ cellHorizEdges R, horizEdgeWeight R p) * (β * frobNormSq A₁) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => by ring
      _ = (R : ℝ) ^ 2 * β * frobNormSq A₁ := by
          rw [sum_horizEdgeWeight R hR]; ring
  have hsum2 :
      |∑ p ∈ cellVertEdges R,
        vertEdgeWeight R p * C.vertCoupling p *
          ((M.ρ (ω p))ᴴ * (A₂ * A₂) * M.ρ (ω (p.1, p.2 + 1))).trace.re| ≤
      (R : ℝ) ^ 2 * β * frobNormSq A₂ := by
    calc |∑ p ∈ cellVertEdges R,
            vertEdgeWeight R p * C.vertCoupling p *
              ((M.ρ (ω p))ᴴ * (A₂ * A₂) * M.ρ (ω (p.1, p.2 + 1))).trace.re|
        ≤ ∑ p ∈ cellVertEdges R,
            |vertEdgeWeight R p * C.vertCoupling p *
              ((M.ρ (ω p))ᴴ * (A₂ * A₂) * M.ρ (ω (p.1, p.2 + 1))).trace.re| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ cellVertEdges R, vertEdgeWeight R p * β * frobNormSq A₂ := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (vertEdgeWeight_nonneg R p)]
          have hc := C.vert_bound p
          have htr := abs_re_trace_contact_le A₂ (M.ρ (ω p)) (M.ρ (ω (p.1, p.2 + 1)))
            hA₂ (M.ρ_unitary _) (M.ρ_unitary _)
          have h1 : |C.vertCoupling p| *
              |((M.ρ (ω p))ᴴ * (A₂ * A₂) * M.ρ (ω (p.1, p.2 + 1))).trace.re| ≤
              β * frobNormSq A₂ :=
            mul_le_mul hc htr (abs_nonneg _) hβ
          have h2 := mul_le_mul_of_nonneg_left h1 (vertEdgeWeight_nonneg R p)
          linarith
      _ = (∑ p ∈ cellVertEdges R, vertEdgeWeight R p) * (β * frobNormSq A₂) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => by ring
      _ = (R : ℝ) ^ 2 * β * frobNormSq A₂ := by
          rw [sum_vertEdgeWeight R hR]; ring
  have hcomb :
      -((∑ p ∈ cellHorizEdges R,
          horizEdgeWeight R p * C.horizCoupling p *
            ((M.ρ (ω p))ᴴ * (A₁ * A₁) * M.ρ (ω (p.1 + 1, p.2))).trace.re) +
        (∑ p ∈ cellVertEdges R,
          vertEdgeWeight R p * C.vertCoupling p *
            ((M.ρ (ω p))ᴴ * (A₂ * A₂) * M.ρ (ω (p.1, p.2 + 1))).trace.re)) ≤
      (R : ℝ) ^ 2 * β := by
    have h1 := neg_le_of_abs_le hsum1
    have h2 := neg_le_of_abs_le hsum2
    have hsum : (R : ℝ) ^ 2 * β * frobNormSq A₁ + (R : ℝ) ^ 2 * β * frobNormSq A₂ =
        (R : ℝ) ^ 2 * β := by
      calc (R : ℝ) ^ 2 * β * frobNormSq A₁ + (R : ℝ) ^ 2 * β * frobNormSq A₂
          = (R : ℝ) ^ 2 * β * (frobNormSq A₁ + frobNormSq A₂) := by ring
        _ = (R : ℝ) ^ 2 * β := by rw [hunit, mul_one]
    linarith
  have hdiv := mul_le_mul_of_nonneg_left hcomb (div_nonneg zero_le_one hR2pos.le)
  have hrhs : (1 : ℝ) / (R : ℝ) ^ 2 * ((R : ℝ) ^ 2 * β) = β := by
    field_simp [hR2pos.ne']
  linarith

private lemma continuous_extendConfig_at (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C : PinnedCellData M β R) (p : LatticeSite) :
    Continuous (fun η : {x // x ∈ cellInterior R} → M.G => C.extendConfig η p) := by
  unfold PinnedCellData.extendConfig
  by_cases hp : p ∈ cellInterior R
  · simp only [hp, dite_true]
    exact continuous_apply (⟨p, hp⟩ : {x // x ∈ cellInterior R})
  · simp only [hp, dite_false]
    exact continuous_const

private lemma continuous_mat_trace_re {N : ℕ} :
    Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => A.trace.re) := by
  have htr : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => A.trace) := by
    unfold Matrix.trace Matrix.diag
    exact continuous_finsetSum _ fun i _ =>
      (continuous_apply i).comp (continuous_apply i)
  exact Complex.continuous_re.comp htr

private lemma continuous_conjTranspose_mat {N : ℕ} :
    Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => Aᴴ) :=
  continuous_pi fun i => continuous_pi fun j =>
    continuous_star.comp ((continuous_apply i).comp (continuous_apply j))

private lemma continuous_pinnedCellBoltzmann (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C : PinnedCellData M β R) :
    Continuous (pinnedCellBoltzmann M C) := by
  unfold pinnedCellBoltzmann
  refine Real.continuous_exp.comp (Continuous.add ?_ ?_)
  · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
    unfold PCMGroupRep.interaction frobInner
    refine continuous_mat_trace_re.comp ?_
    exact (continuous_conjTranspose_mat.comp (M.ρ_continuous.comp (continuous_extendConfig_at M C p))).matrix_mul
      (M.ρ_continuous.comp (continuous_extendConfig_at M C (p.1 + 1, p.2)))
  · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
    unfold PCMGroupRep.interaction frobInner
    refine continuous_mat_trace_re.comp ?_
    exact (continuous_conjTranspose_mat.comp (M.ρ_continuous.comp (continuous_extendConfig_at M C p))).matrix_mul
      (M.ρ_continuous.comp (continuous_extendConfig_at M C (p.1, p.2 + 1)))

private lemma continuous_pinnedCellContact (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C : PinnedCellData M β R) (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    Continuous (fun η => pinnedCellContact M C A₁ A₂ (C.extendConfig η)) := by
  unfold pinnedCellContact
  refine Continuous.mul continuous_const (Continuous.add ?_ ?_)
  · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
    refine continuous_mat_trace_re.comp ?_
    exact ((continuous_conjTranspose_mat.comp (M.ρ_continuous.comp (continuous_extendConfig_at M C p))).matrix_mul
      continuous_const).matrix_mul
      (M.ρ_continuous.comp (continuous_extendConfig_at M C (p.1 + 1, p.2)))
  · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
    refine continuous_mat_trace_re.comp ?_
    exact ((continuous_conjTranspose_mat.comp (M.ρ_continuous.comp (continuous_extendConfig_at M C p))).matrix_mul
      continuous_const).matrix_mul
      (M.ρ_continuous.comp (continuous_extendConfig_at M C (p.1, p.2 + 1)))

private lemma pinnedCellZ_pos (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C : PinnedCellData M β R) :
    0 < pinnedCellZ M C := by
  unfold pinnedCellZ
  have hcont := continuous_pinnedCellBoltzmann M C
  have hpos : ∀ η, 0 < pinnedCellBoltzmann M C η := fun η => Real.exp_pos _
  obtain ⟨η₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  have hcpos : 0 < pinnedCellBoltzmann M C η₀ := hpos η₀
  have hint : Integrable (pinnedCellBoltzmann M C) (M.productHaar {x // x ∈ cellInterior R}) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle : pinnedCellBoltzmann M C η₀ ≤
      ∫ η, pinnedCellBoltzmann M C η ∂(M.productHaar {x // x ∈ cellInterior R}) := by
    calc pinnedCellBoltzmann M C η₀
        = ∫ _η : {x // x ∈ cellInterior R} → M.G, pinnedCellBoltzmann M C η₀
            ∂(M.productHaar {x // x ∈ cellInterior R}) := by
          simp
      _ ≤ ∫ η, pinnedCellBoltzmann M C η ∂(M.productHaar {x // x ∈ cellInterior R}) :=
          integral_mono (integrable_const _) hint (fun η => hmin (Set.mem_univ η))
  linarith

private lemma pinnedCellHessian_le_beta (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β)
    {R : ℕ} (hR : 1 ≤ R) (C : PinnedCellData M β R)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA₁ : A₁ᴴ = -A₁) (hA₂ : A₂ᴴ = -A₂)
    (hunit : frobNormSq A₁ + frobNormSq A₂ = 1) :
    pinnedCellHessian M C A₁ A₂ ≤ β := by
  unfold pinnedCellHessian pinnedCellExpect
  have hZpos : 0 < pinnedCellZ M C := pinnedCellZ_pos M C
  have hvar_nonneg :
      0 ≤ (pinnedCellZ M C)⁻¹ *
        ∫ η, pinnedCellBoltzmann M C η *
          (pinnedCellCurrent M C A₁ A₂ (C.extendConfig η) -
            (pinnedCellZ M C)⁻¹ *
              ∫ η', pinnedCellBoltzmann M C η' *
                pinnedCellCurrent M C A₁ A₂ (C.extendConfig η')
                ∂(M.productHaar {x // x ∈ cellInterior R})) ^ 2
          ∂(M.productHaar {x // x ∈ cellInterior R}) := by
    refine mul_nonneg (inv_nonneg.mpr hZpos.le) ?_
    exact integral_nonneg fun η => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hcont_boltz := continuous_pinnedCellBoltzmann M C
  have hcont_contact := continuous_pinnedCellContact M C A₁ A₂
  have hint_num : Integrable (fun η => pinnedCellBoltzmann M C η *
      pinnedCellContact M C A₁ A₂ (C.extendConfig η))
      (M.productHaar {x // x ∈ cellInterior R}) :=
    (hcont_boltz.mul hcont_contact).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_den : Integrable (fun η => pinnedCellBoltzmann M C η * β)
      (M.productHaar {x // x ∈ cellInterior R}) :=
    (hcont_boltz.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnum_le :
      ∫ η, pinnedCellBoltzmann M C η * pinnedCellContact M C A₁ A₂ (C.extendConfig η)
        ∂(M.productHaar {x // x ∈ cellInterior R}) ≤
      pinnedCellZ M C * β := by
    calc ∫ η, pinnedCellBoltzmann M C η * pinnedCellContact M C A₁ A₂ (C.extendConfig η)
            ∂(M.productHaar {x // x ∈ cellInterior R})
        ≤ ∫ η, pinnedCellBoltzmann M C η * β
            ∂(M.productHaar {x // x ∈ cellInterior R}) :=
          integral_mono hint_num hint_den fun η =>
            mul_le_mul_of_nonneg_left
              (pinnedCellContact_le_beta M hβ hR C A₁ A₂ hA₁ hA₂ hunit _)
              (Real.exp_pos _).le
      _ = (∫ η, pinnedCellBoltzmann M C η ∂(M.productHaar {x // x ∈ cellInterior R})) * β :=
          integral_mul_const _ _
      _ = pinnedCellZ M C * β := rfl
  have hexp_le :
      (pinnedCellZ M C)⁻¹ *
        ∫ η, pinnedCellBoltzmann M C η * pinnedCellContact M C A₁ A₂ (C.extendConfig η)
          ∂(M.productHaar {x // x ∈ cellInterior R}) ≤ β := by
    calc (pinnedCellZ M C)⁻¹ *
            ∫ η, pinnedCellBoltzmann M C η * pinnedCellContact M C A₁ A₂ (C.extendConfig η)
              ∂(M.productHaar {x // x ∈ cellInterior R})
        ≤ (pinnedCellZ M C)⁻¹ * (pinnedCellZ M C * β) :=
          mul_le_mul_of_nonneg_left hnum_le (inv_nonneg.mpr hZpos.le)
      _ = β := by field_simp [hZpos.ne']
  linarith

/-! ### Main Concrete Pinned-Cell Supremum Theorems -/

/-- For every eligible `IsSimpleNonAbelianModel M`, every `β ≥ 0`, and every `R ≥ 1`,
`0` lies in `pinnedCellHessianSet M β R` (witnessed by zero edge couplings `β_e = 0`). -/
public lemma zero_mem_pinnedCellHessianSet (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β : ℝ} (hβ : 0 ≤ β) (R : ℕ) :
    (0 : ℝ) ∈ pinnedCellHessianSet M β R := by
  rcases hM.has_orthonormal_lie_basis with ⟨T, hskew, horth, hexp, _, _, _, _⟩
  let a0 : Fin M.dim := ⟨0, M.dim_pos⟩
  let C0 : PinnedCellData M β R :=
    { pinValues := fun _ => 1
      horizCoupling := fun _ => 0
      vertCoupling := fun _ => 0
      horiz_bound := fun _ => by simpa using hβ
      vert_bound := fun _ => by simpa using hβ }
  refine ⟨C0, T a0, 0, ⟨hskew a0, hexp a0⟩, ⟨by simp, fun _ => ⟨1, by simp⟩⟩, ?_, ?_⟩
  · have h1 : frobNormSq (T a0) = 1 := by
      unfold frobNormSq; simpa using horth a0 a0
    have h0 : frobNormSq (0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) = 0 := by
      unfold frobNormSq frobInner; simp
    linarith
  · unfold pinnedCellHessian pinnedCellExpect pinnedCellContact pinnedCellCurrent
    simp [C0]

/-- `pinnedCellHessianSet M β R` is bounded above by `β` for every `β ≥ 0` and `R ≥ 1`. -/
public lemma bddAbove_pinnedCellHessianSet (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β)
    {R : ℕ} (hR : 1 ≤ R) :
    BddAbove (pinnedCellHessianSet M β R) := by
  refine ⟨β, ?_⟩
  rintro h ⟨C, A₁, A₂, hA₁, hA₂, hunit, rfl⟩
  exact pinnedCellHessian_le_beta M hβ hR C A₁ A₂ hA₁.1 hA₂.1 hunit

/-- Exact nonnegativity `0 ≤ concretePinnedHessianSup M β R` for all `β > 0`, `R ≥ 1`. -/
public theorem concretePinnedHessianSup_nonneg (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β : ℝ} (hβ : 0 < β) {R : ℕ} (hR : 1 ≤ R) :
    0 ≤ concretePinnedHessianSup M β R :=
  le_csSup (bddAbove_pinnedCellHessianSet M hβ.le hR) (zero_mem_pinnedCellHessianSet M hM hβ.le R)

/-- Exact uniform upper bound `concretePinnedHessianSup M β R ≤ β` for all `β > 0`, `R ≥ 1`
(in particular yielding the `R = 1` base stiffness bound `pinnedHessian_init`). -/
public theorem concretePinnedHessianSup_le_beta (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β : ℝ} (hβ : 0 < β) {R : ℕ} (hR : 1 ≤ R) :
    concretePinnedHessianSup M β R ≤ β :=
  csSup_le ⟨0, zero_mem_pinnedCellHessianSet M hM hβ.le R⟩
    (by
      rintro h ⟨C, A₁, A₂, hA₁, hA₂, hunit, rfl⟩
      exact pinnedCellHessian_le_beta M hβ.le hR C A₁ A₂ hA₁.1 hA₂.1 hunit)

end PCMMassGap
