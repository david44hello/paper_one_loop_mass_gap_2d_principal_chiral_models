-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeStepTests30B
import Mathlib

/-!
# Section 3, the core reserve: the direct rows on the actual chords

The rows of `√c₀ d` in a step with truncated kernels, read on turned fields: `v1.tex` lines 875-882.

* `squareAct_injective`: the turns are bijections of the torus.
* `kerX_direct`, `kerX'_direct`, `kerX_aux_zero`: the folded truncated kernels are differences.
* `fineStack_direct`, `coarseStack_direct`: a direct row is `√(c₀/8)` times a difference of two spins.
* `rowChord_direct`: `rowChord` returns the chord of the bond.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

/-! ### 1. Turns and unit steps -/

/-- Unit step of the torus in direction `j`, indexed as in `unitAxisStep`. -/
def axisStep (n : ℕ) (j : Fin 2) : TorusSite n := if j = 1 then stepY n else stepX n

lemma axisStep_ne_zero {n : ℕ} (hn : 2 ≤ n) (j : Fin 2) : axisStep n j ≠ 0 := by
  have : Fact (1 < n) := ⟨hn⟩
  unfold axisStep
  fin_cases j <;> simp [stepX, stepY, Prod.ext_iff]

lemma squareAct_injective {A : Type*} [AddCommGroup A] (κ : A) (g : Fin 8) :
    Function.Injective (squareAct κ g) := by
  rintro ⟨x1, x2⟩ ⟨y1, y2⟩ h
  fin_cases g <;> simp only [squareAct, Prod.mk.injEq, sub_right_inj] at h ⊢ <;> tauto

lemma fineTurn_bijective (m L : ℕ) [NeZero (m * L)] (g : Fin 8) :
    Function.Bijective (fineTurn m L g) :=
  Finite.injective_iff_bijective.mp (squareAct_injective _ g)

lemma coarseTurn_bijective (m : ℕ) [NeZero m] (g : Fin 8) : Function.Bijective (coarseTurn m g) :=
  Finite.injective_iff_bijective.mp (squareAct_injective _ g)

/-! ### 2. The direct kernels -/

lemma latDist_self (x : LatticeSite) : latDist x x = 0 := by simp [latDist]

lemma latDist_axis (x : LatticeSite) (j : Fin 2) :
    latDist x (x.1 + (unitAxisStep j).1, x.2 + (unitAxisStep j).2) = 1 := by
  fin_cases j <;> simp [latDist, unitAxisStep]

/-- The direct kernel is supported on the two ends of its bond. -/
lemma X_direct_support {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (j : Fin 2)
    (u p : LatticeSite) (hp : fam.X_ker h (⟨j.1, by omega⟩, u) p ≠ 0) : latDist u p ≤ 1 := by
  by_contra hc
  apply hp
  rw [fam.X_direct h j]
  have h1 : p ≠ (u.1 + (unitAxisStep j).1, u.2 + (unitAxisStep j).2) := by
    rintro rfl; exact hc (latDist_axis u j).le
  have h2 : p ≠ u := by rintro rfl; exact hc (by rw [latDist_self]; norm_num)
  simp [h1, h2]

/-- At depth zero the second part of the kernel has the same support. -/
lemma X_aux_zero_support {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (j : Fin 2)
    (u p : LatticeSite) (hp : fam.X_ker 0 (⟨j.1 + 2, by omega⟩, u) p ≠ 0) : latDist u p ≤ 1 := by
  by_contra hc
  apply hp
  rw [fam.X_aux 0 j]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [fam.ell_zero, fam.ell_zero, ite_eq_right, ite_eq_right, sub_zero]
  · rintro ⟨-, h⟩
    rw [Prod.ext_iff] at h
    simp only at h
    have : p = u := Prod.ext (by omega) (by omega)
    subst this; exact hc (by rw [latDist_self]; norm_num)
  · rintro ⟨-, h⟩
    rw [Prod.ext_iff] at h
    simp only at h
    have : p = (u.1 + (unitAxisStep k).1, u.2 + (unitAxisStep k).2) :=
      Prod.ext (by simp only; omega) (by simp only; omega)
    subst this; exact hc (latDist_axis u k).le

section Rows

variable {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m]

/-- If the cut keeps nearest neighbors, the direct part of `X_h` on the fine torus is a difference. -/
lemma StepModel.kerX_direct (hcut : ∀ d : ℝ, d ≤ 1 → 𝒮.cut d) (j : Fin 2) (x y : TorusSite (m * L)) :
    𝒮.kerX m (⟨j.1, by omega⟩, x) y = Real.sqrt 𝒮.fam.c0 *
      ((if y = x + axisStep (m * L) j then 1 else 0) - if y = x then 1 else 0) := by
  rw [axisStep, ← torusXAt_direct 𝒮.fam 𝒮.h (m * L) j x y]
  unfold StepModel.kerX torusXAt
  refine tsum_congr fun k => ?_
  dsimp only
  split_ifs with hc
  · rfl
  · by_contra hne
    exact hc (hcut _ (X_direct_support 𝒮.fam 𝒮.h j _ _ (Ne.symm hne)))

/-- At depth zero the second part of `X_0` on the fine torus is a difference as well. -/
lemma StepModel.kerX_aux_zero (h0 : 𝒮.h = 0) (hcut : ∀ d : ℝ, d ≤ 1 → 𝒮.cut d) (j : Fin 2)
    (x y : TorusSite (m * L)) :
    𝒮.kerX m (⟨j.1 + 2, by omega⟩, x) y = Real.sqrt (1 - 𝒮.fam.c0) *
      ((if y = x + axisStep (m * L) j then 1 else 0) - if y = x then 1 else 0) := by
  rw [axisStep, ← torusXAt_aux_zero 𝒮.fam (m * L) j x y]
  unfold StepModel.kerX torusXAt
  rw [h0]
  refine tsum_congr fun k => ?_
  dsimp only
  split_ifs with hc
  · rfl
  · by_contra hne
    exact hc (hcut _ (X_aux_zero_support 𝒮.fam j _ _ (Ne.symm hne)))

omit [NeZero L] in
/-- If the cut keeps lengths up to `L`, the direct part of `X_{h+1}` on the coarse torus is a difference. -/
lemma StepModel.kerX'_direct (hcut : ∀ d : ℝ, d ≤ L → 𝒮.cut d) (j : Fin 2) (x y : TorusSite m) :
    𝒮.kerX' m (⟨j.1, by omega⟩, x) y = Real.sqrt 𝒮.fam.c0 *
      ((if y = x + axisStep m j then 1 else 0) - if y = x then 1 else 0) := by
  rw [axisStep, ← torusXAt_direct 𝒮.fam (𝒮.h + 1) m j x y]
  unfold StepModel.kerX' torusXAt
  refine tsum_congr fun k => ?_
  dsimp only
  split_ifs with hc
  · rfl
  · by_contra hne
    refine hc (hcut _ ?_)
    have h1 := X_direct_support 𝒮.fam (𝒮.h + 1) j _ _ (Ne.symm hne)
    calc (L : ℝ) * latDist (liftSite x) _ ≤ (L : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg L)
      _ = L := mul_one _

/-! ### 3. The direct rows -/

lemma sum_difference_smul_plain {N n : ℕ} [NeZero n] (c : ℝ) (x z : TorusSite n)
    (A : TorusSite n → Matrix (Fin N) (Fin N) ℂ) :
    ∑ y : TorusSite n, ((c * ((if y = z then 1 else 0) - if y = x then 1 else 0) : ℝ) : ℂ) • A y
      = (c : ℂ) • (A z - A x) := by
  have h : ∀ y : TorusSite n,
      ((c * ((if y = z then 1 else 0) - if y = x then 1 else 0) : ℝ) : ℂ) • A y =
      (if y = z then (c : ℂ) • A y else 0) - if y = x then (c : ℂ) • A y else 0 := by
    intro y
    split_ifs <;> simp
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← smul_sub]

lemma StepModel.fineStack_direct (hcut : ∀ d : ℝ, d ≤ 1 → 𝒮.cut d) (q : TorusConfig M (m * L))
    (g : Fin 8) (j : Fin 2) (x : TorusSite (m * L)) :
    𝒮.fineStack m q (g, ⟨j.1, by omega⟩, x) = ((rowWeight : ℝ) : ℂ) • ((Real.sqrt 𝒮.fam.c0 : ℝ) : ℂ) •
      (M.ρ (q (fineTurn m L g (x + axisStep (m * L) j))) - M.ρ (q (fineTurn m L g x))) := by
  unfold StepModel.fineStack
  simp_rw [𝒮.kerX_direct m hcut j x]
  rw [sum_difference_smul_plain (Real.sqrt 𝒮.fam.c0) x (x + axisStep (m * L) j)
    (fun y => M.ρ (q (fineTurn m L g y)))]

lemma StepModel.fineStack_aux_zero (h0 : 𝒮.h = 0) (hcut : ∀ d : ℝ, d ≤ 1 → 𝒮.cut d)
    (q : TorusConfig M (m * L)) (g : Fin 8) (j : Fin 2) (x : TorusSite (m * L)) :
    𝒮.fineStack m q (g, ⟨j.1 + 2, by omega⟩, x) =
      ((rowWeight : ℝ) : ℂ) • ((Real.sqrt (1 - 𝒮.fam.c0) : ℝ) : ℂ) •
        (M.ρ (q (fineTurn m L g (x + axisStep (m * L) j))) - M.ρ (q (fineTurn m L g x))) := by
  unfold StepModel.fineStack
  simp_rw [𝒮.kerX_aux_zero m h0 hcut j x]
  rw [sum_difference_smul_plain (Real.sqrt (1 - 𝒮.fam.c0)) x (x + axisStep (m * L) j)
    (fun y => M.ρ (q (fineTurn m L g y)))]

omit [NeZero L] in
lemma StepModel.coarseStack_direct(hcut : ∀ d : ℝ, d ≤ L → 𝒮.cut d) (V : TorusConfig M m)
    (g : Fin 8) (j : Fin 2) (x : TorusSite m) :
    𝒮.coarseStack m V (g, ⟨j.1, by omega⟩, x) = ((rowWeight : ℝ) : ℂ) •
      ((Real.sqrt 𝒮.fam.c0 : ℝ) : ℂ) •
      (M.ρ (V (coarseTurn m g (x + axisStep m j))) - M.ρ (V (coarseTurn m g x))) := by
  unfold StepModel.coarseStack
  simp_rw [𝒮.kerX'_direct m hcut j x]
  rw [sum_difference_smul_plain (Real.sqrt 𝒮.fam.c0) x (x + axisStep m j)
    (fun y => M.ρ (V (coarseTurn m g y)))]

/-- Square of a direct row: `c₀ r² / 8`. -/
lemma frobNormSq_direct_row (M : PCMGroupRep) {c : ℝ} (hc : 0 ≤ c) (u v : M.G) :
    frobNormSq (((StepModel.rowWeight : ℝ) : ℂ) • ((Real.sqrt c : ℝ) : ℂ) • (M.ρ u - M.ρ v)) =
      c * M.chordDist u v ^ 2 / 8 := by
  rw [frobNormSq_real_smul_def, frobNormSq_real_smul_def, Real.sq_sqrt hc, chordDist_sq_def]
  unfold StepModel.rowWeight
  rw [Real.sq_sqrt (by norm_num)]
  ring

lemma chordDist_nonneg_def (M : PCMGroupRep) (u v : M.G) : 0 ≤ M.chordDist u v := Real.sqrt_nonneg _

omit [NeZero L] in
/-- `rowChord` returns the chord of the bond of a direct row. -/
lemma StepModel.rowChord_direct (u v : M.G) :
    𝒮.rowChord (((StepModel.rowWeight : ℝ) : ℂ) • ((Real.sqrt 𝒮.fam.c0 : ℝ) : ℂ) • (M.ρ u - M.ρ v)) =
      M.chordDist u v := by
  unfold StepModel.rowChord
  rw [frobNormSq_direct_row M 𝒮.fam.hc0.le, ← Real.sqrt_mul (by have := 𝒮.fam.hc0; positivity)]
  have h : 8 / 𝒮.fam.c0 * (𝒮.fam.c0 * M.chordDist u v ^ 2 / 8) = M.chordDist u v ^ 2 := by
    have := 𝒮.fam.hc0.ne'
    field_simp
  rw [h, Real.sqrt_sq (chordDist_nonneg_def M u v)]

end Rows

end PCMMassGap
