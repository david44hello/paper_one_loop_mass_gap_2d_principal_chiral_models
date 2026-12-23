-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeStep30B
public import PCMMassGap.Proofs.SectionThreeOrbitZero30B
import Mathlib

/-!
# Section 3, the vacuum part: a fine vertex at constant spins

`StepModel.vacx_vertex_const`: at constant output spins and without fluctuation a fine vertex is `b / 2` times the square of
the defect of its row. The defect is the value of the row on constants. It is zero for the complete kernels. For cut kernels
it is only exponentially small, so with `b = g⁻²` the vertex diverges as `g → 0`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

namespace StepModel

variable {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m]

/-- The value of a fine row on constants. -/
noncomputable def rowDefect (f : FineRow m L) : ℝ :=
  rowWeight * (∑ y, 𝒮.kerX m f.2 y - ∑ E : Fin 4 × TorusSite m, 𝒮.kerMf m f.2 E * ∑ Z, 𝒮.kerX' m E Z)

lemma vacx_resF_one (f : FineRow m L) :
    𝒮.resF m (fun _ => 1) (fun _ => 1) f =
      ((𝒮.rowDefect m f : ℝ) : ℂ) • (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) := by
  unfold resF fineStack nuOf coarseStack rowDefect
  simp only [map_one, Matrix.conjTranspose_one, mul_one, ← Finset.sum_smul, smul_smul, ← sub_smul]
  congr 1
  push_cast
  rw [mul_sub, Finset.mul_sum (s := (Finset.univ : Finset (Fin 4 × TorusSite m)))]
  congr 1
  exact Finset.sum_congr rfl fun E _ => by ring

lemma vacx_resO_one (o : ObsRow m) : ∃ c : ℝ, 𝒮.resO m (fun _ => 1) (fun _ => 1) o =
    ((c : ℝ) : ℂ) • (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) := by
  have h1 : 𝒮.blockMean m (fun _ => 1) (coarseTurn m o.1 o.2) = 1 := by
    unfold blockMean blockMatrixMean readTorusBlock
    simp only [map_one, ← Finset.sum_smul]
    rw [← Complex.ofReal_sum, 𝒮.spec.hb_sum, Complex.ofReal_one, one_smul]
  have h2 : M.ρ (𝒮.spec.proj 1) = 1 := by
    have h3 := pProj_one (M := M) (spec := 𝒮.spec) (0, 0)
    unfold pProj at h3
    rwa [pMean_one fun _ => rfl] at h3
  refine ⟨-(rowWeight * ∑ E : Fin 4 × TorusSite m, 𝒮.kerMc m o.2 E * ∑ Z, 𝒮.kerX' m E Z), ?_⟩
  unfold resO wOf coarseStack
  rw [h1, h2]
  simp only [map_one, Matrix.conjTranspose_one, mul_one, sub_self, smul_zero, zero_sub, ← Finset.sum_smul, smul_smul,
    ← neg_smul]
  congr 1
  push_cast
  rw [Finset.mul_sum (s := (Finset.univ : Finset (Fin 4 × TorusSite m)))]
  congr 1
  exact Finset.sum_congr rfl fun E _ => by ring

/-- The frame does not see multiples of the identity. -/
lemma vacx_frame_one {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hT : IsLieFrame M T) (a : Fin M.dim)
    (c : ℝ) : frobInner (T a) (((c : ℝ) : ℂ) • (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)) = 0 := by
  have h1 : (T a).trace.re = 0 := by
    have h2 := congrArg (fun A => (Matrix.trace A).re) (hT.skew a)
    simp only [Matrix.trace_conjTranspose, Matrix.trace_neg, Complex.neg_re] at h2
    have h3 : (star (T a).trace).re = (T a).trace.re := Complex.conj_re _
    rw [h3] at h2
    linarith
  unfold frobInner
  rw [hT.skew a, Matrix.mul_smul, mul_one, Matrix.trace_smul, Matrix.trace_neg, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.neg_re, h1]
  simp

/-- **A fine vertex at constant spins.** -/
theorem vacx_vertex_const (hT : IsLieFrame M 𝒮.T) (b : ℝ) (f : FineRow m L) :
    𝒮.vertex m b (fun _ => 1) 0 (.inl (.inl f)) = b / 2 * (𝒮.rowDefect m f ^ 2 * M.repDim) := by
  have hbase : baseCfg (L := L) m (fun _ => (1 : M.G)) = fun _ => 1 := rfl
  have hF : ∀ f a, 𝒮.affF m (fun _ => 1) f a = 0 := fun f a => by
    unfold affF; rw [hbase, vacx_resF_one]; exact vacx_frame_one hT a _
  have hO : ∀ o a, 𝒮.affO m (fun _ => 1) o a = 0 := fun o a => by
    obtain ⟨c, hc⟩ := 𝒮.vacx_resO_one m o
    unfold affO; rw [hbase, hc]; exact vacx_frame_one hT a _
  have hmu : ∀ x a, 𝒮.predMean m (fun _ => 1) x a = 0 := fun x a => by
    unfold predMean affGrad; simp [hF, hO]
  have hang : 𝒮.angle m b (fun _ => 1) 0 = fun _ _ => 0 := by
    funext x a; unfold angle; rw [hmu]; simp
  have hspin : 𝒮.spin m b (fun _ => 1) 0 = fun _ => 1 := by
    funext x
    unfold spin
    rw [hang, mul_one]
    exact expG_zero M 𝒮.T
  have hlin : ∀ a, 𝒮.linF m (fun _ _ => 0) f a = 0 := fun a => by unfold linF; simp
  change b / 2 * (frobNormSq (𝒮.resF m (fun _ => 1) (𝒮.spin m b (fun _ => 1) 0) f) -
    ∑ a, (𝒮.linF m (𝒮.angle m b (fun _ => 1) 0) f a + 𝒮.affF m (fun _ => 1) f a) ^ 2) = _
  rw [hspin, hang, vacx_resF_one]
  simp only [hlin, hF, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, sub_zero]
  congr 1
  unfold frobNormSq frobInner
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, one_mul, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
  rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.natCast_re]
  ring

end StepModel

end PCMMassGap
