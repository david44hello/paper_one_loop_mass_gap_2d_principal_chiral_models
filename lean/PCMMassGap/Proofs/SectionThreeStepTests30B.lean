-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeRows30B
public import PCMMassGap.Proofs.SectionThreeTests30B
import Mathlib

/-!
# Section 3: checks of the energy rows

* `rows_sum`: the rows `F, B, C, U, N + Z` add up to the input energy plus the observation energy minus the
  output energy, `[SharpO4, (5.15)]`.
* `resF_const`: the fine rows vanish at a constant configuration if the kernels annihilate constants.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

section Bilinear

variable {N : ℕ}

lemma frobInner_add_right_t (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  simp [frobInner, Matrix.mul_add, Matrix.trace_add]

lemma frobInner_sub_right_t (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (B - C) = frobInner A B - frobInner A C := by
  simp [frobInner, Matrix.mul_sub, Matrix.trace_sub]

lemma frobInner_smul_right_t (c : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A ((c : ℂ) • B) = c * frobInner A B := by
  simp [frobInner, Matrix.trace_smul]

lemma frobInner_comm_t (A B : Matrix (Fin N) (Fin N) ℂ) : frobInner A B = frobInner B A := by
  unfold frobInner
  have h : (Aᴴ * B)ᴴ = Bᴴ * A := by simp [Matrix.conjTranspose_mul]
  rw [← h, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

lemma frobInner_smul_left_t (c : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner ((c : ℂ) • A) B = c * frobInner A B := by
  rw [frobInner_comm_t, frobInner_smul_right_t, frobInner_comm_t]

lemma frobInner_sum_right_t {ι : Type*} (s : Finset ι) (A : Matrix (Fin N) (Fin N) ℂ)
    (B : ι → Matrix (Fin N) (Fin N) ℂ) : frobInner A (∑ i ∈ s, B i) = ∑ i ∈ s, frobInner A (B i) := by
  induction s using Finset.induction_on with
  | empty => simp [frobInner]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, frobInner_add_right_t, ih]

lemma frobInner_sum_left_t {ι : Type*} (s : Finset ι) (A : Matrix (Fin N) (Fin N) ℂ)
    (B : ι → Matrix (Fin N) (Fin N) ℂ) : frobInner (∑ i ∈ s, B i) A = ∑ i ∈ s, frobInner (B i) A := by
  rw [frobInner_comm_t, frobInner_sum_right_t]
  exact Finset.sum_congr rfl fun i _ => frobInner_comm_t _ _

lemma frobNormSq_sub_t (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (A - B) = frobNormSq A - 2 * frobInner B A + frobNormSq B := by
  have h1 : ∀ C : Matrix (Fin N) (Fin N) ℂ, frobNormSq C = frobInner C C := fun C => rfl
  rw [h1, h1, h1, frobInner_sub_right_t, frobInner_comm_t (A - B) A, frobInner_comm_t (A - B) B,
    frobInner_sub_right_t, frobInner_sub_right_t, frobInner_comm_t A B]
  ring

end Bilinear

namespace StepModel

variable {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m]

/-- `M* ` is the adjoint of `ζ ↦ (ν, w)`. -/
lemma adjoint_identity (ζ : CoarseRow m → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (A : FineRow m L → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (B : ObsRow m → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    ∑ E, frobInner (ζ E) (𝒮.adjOf m A B E) =
      (∑ f, frobInner (𝒮.nuOf m ζ f) (A f)) + ∑ o, frobInner (𝒮.wOf m ζ o) (B o) := by
  simp only [adjOf, nuOf, wOf, frobInner_add_right_t, frobInner_sum_right_t, frobInner_sum_left_t,
    frobInner_smul_right_t, frobInner_smul_left_t, Finset.sum_add_distrib]
  congr 1
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun g _ => Finset.sum_comm
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun g _ => Finset.sum_comm

/-- The rows add up to `E_in + |Y|²/2 - E_out`. -/
theorem rows_sum (d0 t t' : ℝ) (V : TorusConfig M m) (q : TorusConfig M (m * L))
    (tag : TorusSite m → Fin L × Fin L) :
    (∑ f, 𝒮.rowF m d0 t t' V q f) + (∑ o, 𝒮.rowB m t' V q tag o) +
        ∑ E, (𝒮.rowC m d0 t' V E + 𝒮.rowU m t' V q tag E + 𝒮.rowN m t' V E) =
      (∑ f : FineRow m L, 𝒮.rowEnergy d0 t ((f.2.1 : ℕ) < 2) (𝒮.fineMask m t q f) (𝒮.fineStack m q f)) +
        (∑ o, frobNormSq (𝒮.obsStack m V q tag o) / 2) -
        ∑ E : CoarseRow m,
          𝒮.rowEnergy d0 t' ((E.2.1 : ℕ) < 2) (𝒮.coarseMask m t' V E) (𝒮.coarseStack m V E) := by
  have h1 := 𝒮.adjoint_identity m (𝒮.zeta m t' V) (𝒮.fineStack m q) (𝒮.obsStack m V q tag)
  have h2 := 𝒮.adjoint_identity m (𝒮.zeta m t' V) (𝒮.nuOf m (𝒮.zeta m t' V)) (𝒮.wOf m (𝒮.zeta m t' V))
  have h3 : ∀ C : Matrix (Fin M.repDim) (Fin M.repDim) ℂ, frobInner C C = frobNormSq C := fun C => rfl
  simp only [rowF, rowB, rowC, rowU, rowN, frobInner_sub_right_t, frobNormSq_sub_t, h3, sub_div,
    add_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div] at h1 h2 ⊢
  rw [h1, h2, ← Finset.mul_sum]
  ring

omit [NeZero L] in
/-- If the kernel of `X_{h+1}` annihilates constants, the coarse stack of a constant field is zero. -/
lemma coarseStack_const (hX : ∀ e, ∑ y, 𝒮.kerX' m e y = 0) (g : M.G) (E : CoarseRow m) :
    𝒮.coarseStack m (fun _ => g) E = 0 := by
  unfold coarseStack
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, hX]
  simp

/-- The fine rows vanish at a constant configuration. -/
lemma resF_const (hX' : ∀ e, ∑ y, 𝒮.kerX' m e y = 0) (hX : ∀ e, ∑ y, 𝒮.kerX m e y = 0) (g : M.G)
    (f : FineRow m L) : 𝒮.resF m (fun _ => g) (fun _ => g) f = 0 := by
  have h1 : 𝒮.fineStack m (fun _ => g) f = 0 := by
    unfold fineStack
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hX]
    simp
  have h2 : 𝒮.nuOf m (𝒮.coarseStack m (fun _ => g)) f = 0 := by
    unfold nuOf
    simp [𝒮.coarseStack_const m hX']
  unfold resF
  rw [h1, h2]
  simp

end StepModel

end PCMMassGap
