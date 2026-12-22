-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeReserveTorus30B
import Mathlib

/-!
# Section 3, the core reserve: the completion identities on the torus

The identities `[SharpO4, (4.7), (4.8), (4.10)]` for the folded complete kernels, and their consequences for
matrix fields read on a turned configuration.

* `torus_completion`: `M* M + N* N = 1`.
* `torus_NX`: `N X_{h+1} = 0`.
* `full_adjoint`: `M* (X q, V - Q q) = X_{h+1} V`.
* `gramN_weight`: exponential decay of `N* N`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

set_option linter.unusedSectionVars false

/-! ### 1. The averaging kernel -/

lemma blockAvgKernel_shiftInv (m L : ℕ) :
    ShiftInv m (m * L) (blockAvgKernel smoothL5Profile1D L) := by
  intro k w x
  rw [latScale_periodMul]
  set a := latScale (m : ℤ) k
  unfold blockAvgKernel latAdd
  have hc1 : (L : ℤ) * (w.1 + a.1) ≤ x.1 + (latScale (L : ℤ) a).1 ∧
      x.1 + (latScale (L : ℤ) a).1 < (L : ℤ) * (w.1 + a.1) + (L : ℤ) ∧
      (L : ℤ) * (w.2 + a.2) ≤ x.2 + (latScale (L : ℤ) a).2 ∧
      x.2 + (latScale (L : ℤ) a).2 < (L : ℤ) * (w.2 + a.2) + (L : ℤ) ↔
      (L : ℤ) * w.1 ≤ x.1 ∧ x.1 < (L : ℤ) * w.1 + (L : ℤ) ∧
      (L : ℤ) * w.2 ≤ x.2 ∧ x.2 < (L : ℤ) * w.2 + (L : ℤ) := by
    unfold latScale
    constructor <;> intro h <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hd1 : x.1 + (latScale (L : ℤ) a).1 - (L : ℤ) * (w.1 + a.1) = x.1 - (L : ℤ) * w.1 := by
    unfold latScale; ring
  have hd2 : x.2 + (latScale (L : ℤ) a).2 - (L : ℤ) * (w.2 + a.2) = x.2 - (L : ℤ) * w.2 := by
    unfold latScale; ring
  simp only [hc1, hd1, hd2]

/-- Rows of the averaging kernel have a common `ℓ¹` bound. -/
lemma exists_blockAvgKernel_absLe (L : ℕ) :
    ∃ b : ℝ, ∀ w, AbsLe (blockAvgKernel smoothL5Profile1D L w) b := by
  set B : ℝ := ∑ r₁ ∈ Finset.range L, ∑ r₂ ∈ Finset.range L, |blockAvgWeight smoothL5Profile1D L r₁ r₂|
    with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hle : ∀ w x, |blockAvgKernel smoothL5Profile1D L w x| ≤ if x ∈ fineBlockFinset L w then B else 0 := by
    intro w x
    unfold blockAvgKernel
    split_ifs with h1 h2 h2
    · have e1 : (x.1 - (L : ℤ) * w.1).toNat ∈ Finset.range L := by rw [Finset.mem_range]; omega
      have e2 : (x.2 - (L : ℤ) * w.2).toNat ∈ Finset.range L := by rw [Finset.mem_range]; omega
      exact (Finset.single_le_sum (f := fun r₂ => |blockAvgWeight smoothL5Profile1D L
        (x.1 - (L : ℤ) * w.1).toNat r₂|) (fun _ _ => abs_nonneg _) e2).trans
        (Finset.single_le_sum (f := fun r₁ => ∑ r₂ ∈ Finset.range L,
          |blockAvgWeight smoothL5Profile1D L r₁ r₂|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) e1)
    · refine absurd ?_ h2
      simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico]
      exact ⟨⟨h1.1, h1.2.1⟩, ⟨h1.2.2.1, h1.2.2.2⟩⟩
    · simpa using hB0
    · simp
  refine ⟨((L * L : ℕ) : ℝ) * B, fun w S => ?_⟩
  calc ∑ x ∈ S, |blockAvgKernel smoothL5Profile1D L w x|
      ≤ ∑ x ∈ S, if x ∈ fineBlockFinset L w then B else 0 := Finset.sum_le_sum fun x _ => hle w x
    _ = ∑ x ∈ S.filter (fun x => x ∈ fineBlockFinset L w), B := (Finset.sum_filter _ _).symm
    _ ≤ ∑ x ∈ fineBlockFinset L w, B := Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx => (Finset.mem_filter.mp hx).2) fun _ _ _ => hB0
    _ = ((L * L : ℕ) : ℝ) * B := by
        rw [Finset.sum_const, nsmul_eq_mul]
        congr 2
        simp [fineBlockFinset]

section Mean

variable {m L : ℕ} [NeZero m] [NeZero L]

lemma torusQ_eq_sum (hL : 6 ≤ L) (Y : TorusSite m) (x : TorusSite (m * L)) :
    torusQ smoothL5Profile1D L m Y x =
      ∑ p : Fin L × Fin L, smoothL5BumpWeight L p * if blockPt m L Y p = x then (1 : ℝ) else 0 := by
  have h1 := torusQ_apply_eq hL m Y fun z => if z = x then (1 : ℝ) else 0
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
  rw [h1]
  exact Finset.sum_congr rfl fun p _ => by rw [mul_ite, mul_one, mul_zero]; rfl

/-- The block average of a matrix field. -/
lemma torusQ_sum_smul (hL : 6 ≤ L) {N : ℕ} (Y : TorusSite m)
    (A : TorusSite (m * L) → Matrix (Fin N) (Fin N) ℂ) :
    ∑ x, (torusQ smoothL5Profile1D L m Y x : ℂ) • A x =
      ∑ p : Fin L × Fin L, (smoothL5BumpWeight L p : ℂ) • A (blockPt m L Y p) := by
  simp_rw [torusQ_eq_sum hL, Complex.ofReal_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single (blockPt m L Y p)]
  · simp
  · intro x _ hx; simp [Ne.symm hx]
  · simp

end Mean

/-- Exchange of a finite combination of finite combinations. -/
lemma sum_smul_sum_smul {ι κ : Type*} [Fintype ι] [Fintype κ] {N : ℕ} (c : ι → ℝ) (d : ι → κ → ℝ)
    (A : κ → Matrix (Fin N) (Fin N) ℂ) :
    ∑ i, (c i : ℂ) • ∑ k, (d i k : ℂ) • A k = ∑ k, ((∑ i, c i * d i k : ℝ) : ℂ) • A k := by
  simp_rw [Finset.smul_sum, smul_smul, Complex.ofReal_sum, Finset.sum_smul, Complex.ofReal_mul]
  rw [Finset.sum_comm]

namespace StepModel

variable {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m]

/-! ### 2. The complete kernels as foldings -/

lemma kerX_full_eq (e : Fin 4 × TorusSite (m * L)) (y : TorusSite (m * L)) :
    𝒮.full.kerX m e y = foldT (m * L) (𝒮.fam.X_ker 𝒮.h (e.1, liftSite e.2)) y := by
  simp [kerX, full, foldT]

lemma kerX'_full_eq (e : Fin 4 × TorusSite m) (y : TorusSite m) :
    𝒮.full.kerX' m e y = foldT m (𝒮.fam.X_ker (𝒮.h + 1) (e.1, liftSite e.2)) y := by
  simp [kerX', full, foldT]

lemma X_absLe (h : ℕ) (i : Fin 4) (u : LatticeSite) :
    AbsLe (𝒮.fam.X_ker h (i, u)) (opC 𝒮.fam) := fun S =>
  (AbsLe.of_exp 𝒮.fam.hm_op.le (fun z => latDist_nonneg' u z) (X_ker_row 𝒮.fam h i u) S).trans 𝒮.opC_half

lemma X_col_absLe (h : ℕ) (i : Fin 4) (v : LatticeSite) :
    AbsLe (fun u => 𝒮.fam.X_ker h (i, u) v) (opC 𝒮.fam) := fun S =>
  (AbsLe.of_exp 𝒮.fam.hm_op.le (fun z => latDist_nonneg' v z) (X_ker_col 𝒮.fam h i v) S).trans 𝒮.opC_half

lemma M_row_absLe (h : ℕ) (i j : Fin 4) (x : LatticeSite) :
    AbsLe (fun z => 𝒮.fam.M_fine h (i, x) (j, z)) (𝒮.fam.C_M / L) :=
  AbsLe.of_exp 𝒮.fam.hm_op.le (fun z => siteDistToCoarse_nonneg x z) (M_fine_row 𝒮.fam h i j x)

lemma M_col_absLe (h : ℕ) (i j : Fin 4) (z : LatticeSite) :
    AbsLe (fun x => 𝒮.fam.M_fine h (i, x) (j, z)) (𝒮.fam.C_M * L) :=
  AbsLe.of_exp 𝒮.fam.hm_op.le (fun x => siteDistToCoarse_nonneg x z) (M_fine_col 𝒮.fam h i j z)

lemma N_row_absLe (h : ℕ) (s : Fin 5) (j : Fin 4) (w : LatticeSite) :
    AbsLe (fun z => 𝒮.fam.N_ker h (s, w) (j, z)) 𝒮.fam.C_M :=
  AbsLe.of_exp 𝒮.fam.hm_op.le (fun z => latDist_nonneg' w z) (N_ker_row 𝒮.fam h s j w)

lemma N_col_absLe (h : ℕ) (s : Fin 5) (j : Fin 4) (z : LatticeSite) :
    AbsLe (fun w => 𝒮.fam.N_ker h (s, w) (j, z)) 𝒮.fam.C_M :=
  AbsLe.of_exp 𝒮.fam.hm_op.le (fun w => latDist_nonneg' w z) (N_ker_col 𝒮.fam h s j z)

lemma X_shiftInv (h n : ℕ) (i : Fin 4) : ShiftInv n n fun z y => 𝒮.fam.X_ker h (i, z) y :=
  fun _ z y => X_ker_shift 𝒮.fam h i z y _

lemma Xt_shiftInv (h n : ℕ) (i : Fin 4) : ShiftInv n n fun z y => 𝒮.fam.X_ker h (i, y) z :=
  fun _ z y => X_ker_shift 𝒮.fam h i y z _

lemma M_shiftInv (h : ℕ) (i j : Fin 4) : ShiftInv (m * L) m fun x z => 𝒮.fam.M_fine h (i, x) (j, z) := by
  intro k x z
  simp only [latScale_periodMul]
  exact 𝒮.fam.M_translation h i j x z (latScale (m : ℤ) k)

lemma N_shiftInv (h : ℕ) (s : Fin 5) (j : Fin 4) : ShiftInv m m fun w z => 𝒮.fam.N_ker h (s, w) (j, z) :=
  fun _ w z => 𝒮.fam.N_translation h s j w z _

/-- The operator `N_h` on the torus. -/
noncomputable def kerN (s : Fin 5 × TorusSite m) (E : Fin 4 × TorusSite m) : ℝ :=
  foldT m (fun p => 𝒮.fam.N_ker 𝒮.h (s.1, liftSite s.2) (E.1, p)) E.2

lemma kerN_transpose (a : Fin 5) (w : TorusSite m) (j : Fin 4) (Z : TorusSite m) :
    𝒮.kerN m (a, w) (j, Z) = foldT m (fun u => 𝒮.fam.N_ker 𝒮.h (a, u) (j, liftSite Z)) w :=
  foldT_transpose (𝒮.N_shiftInv m 𝒮.h a j) w Z

/-! ### 3. The identities -/

/-- `M_f* X_h = X_{h+1}* Q` on the torus. -/
lemma torus_MX (hL : 6 ≤ L) (E : Fin 4 × TorusSite m) (x : TorusSite (m * L)) :
    ∑ f, 𝒮.full.kerMf m f E * 𝒮.full.kerX m f x =
      ∑ w, 𝒮.full.kerX' m E w * torusQ smoothL5Profile1D L m w x := by
  obtain ⟨j, Z⟩ := E
  obtain ⟨b, hb⟩ := exists_blockAvgKernel_absLe L
  have h1 := foldT_comp_fin (n₁ := m * L) (n₂ := m * L)
    (A := fun (i : Fin 4) u => 𝒮.fam.M_fine 𝒮.h (i, u) (j, liftSite Z))
    (B := fun i z y => 𝒮.fam.X_ker 𝒮.h (i, z) y)
    (fun i => 𝒮.M_col_absLe 𝒮.h i j (liftSite Z)) (fun i z => 𝒮.X_absLe 𝒮.h i z)
    (fun i => 𝒮.X_shiftInv 𝒮.h (m * L) i) x
  have h2 := foldT_comp (n₁ := m) (n₂ := m * L)
    (A := fun w => 𝒮.fam.X_ker (𝒮.h + 1) (j, liftSite Z) w)
    (B := blockAvgKernel smoothL5Profile1D L)
    (𝒮.X_absLe (𝒮.h + 1) j (liftSite Z)) hb (blockAvgKernel_shiftInv m L) x
  have e1 : ∀ f : Fin 4 × TorusSite (m * L), 𝒮.full.kerMf m f (j, Z) * 𝒮.full.kerX m f x =
      foldT (m * L) (fun u => 𝒮.fam.M_fine 𝒮.h (f.1, u) (j, liftSite Z)) f.2 *
        foldT (m * L) (fun y => 𝒮.fam.X_ker 𝒮.h (f.1, liftSite f.2) y) x := by
    intro f
    rw [kerX_full_eq, show f = (f.1, f.2) from rfl, kerMf_full_transpose]
  have e2 : ∀ w : TorusSite m, 𝒮.full.kerX' m (j, Z) w * torusQ smoothL5Profile1D L m w x =
      foldT m (fun w => 𝒮.fam.X_ker (𝒮.h + 1) (j, liftSite Z) w) w *
        foldT (m * L) (blockAvgKernel smoothL5Profile1D L (liftSite w)) x := by
    intro w; rw [kerX'_full_eq]; rfl
  simp_rw [e1, e2]
  rw [h1, h2]
  refine foldT_congr (fun y' => ?_) x
  have := 𝒮.fam.completion_4_8_u 𝒮.h (j, liftSite Z) y'
  simp_rw [𝒮.fam.completion_4_8_V] at this
  exact this

/-- `M* M + N* N = 1` on the torus, `[SharpO4, (4.7)]`. -/
lemma torus_completion (E₁ E₂ : Fin 4 × TorusSite m) :
    (∑ f, 𝒮.full.kerMf m f E₁ * 𝒮.full.kerMf m f E₂) + (∑ w, 𝒮.full.kerX' m E₁ w * 𝒮.full.kerX' m E₂ w) +
      (∑ s, 𝒮.kerN m s E₁ * 𝒮.kerN m s E₂) = if E₁ = E₂ then 1 else 0 := by
  obtain ⟨j, Z⟩ := E₁
  obtain ⟨j', Z'⟩ := E₂
  have hC := 𝒮.fam.hC_M
  have hCL : 0 ≤ 𝒮.fam.C_M / L := div_nonneg hC (Nat.cast_nonneg L)
  have h1 := foldT_comp_fin (n₁ := m * L) (n₂ := m)
    (A := fun (i : Fin 4) u => 𝒮.fam.M_fine 𝒮.h (i, u) (j, liftSite Z))
    (B := fun i z y => 𝒮.fam.M_fine 𝒮.h (i, z) (j', y))
    (fun i => 𝒮.M_col_absLe 𝒮.h i j (liftSite Z)) (fun i z => 𝒮.M_row_absLe 𝒮.h i j' z)
    (fun i => 𝒮.M_shiftInv m 𝒮.h i j') Z'
  have h2 := foldT_comp (n₁ := m) (n₂ := m)
    (A := fun w => 𝒮.fam.X_ker (𝒮.h + 1) (j, liftSite Z) w)
    (B := fun w y => 𝒮.fam.X_ker (𝒮.h + 1) (j', y) w)
    (𝒮.X_absLe (𝒮.h + 1) j (liftSite Z)) (fun w => 𝒮.X_col_absLe (𝒮.h + 1) j' w)
    (𝒮.Xt_shiftInv (𝒮.h + 1) m j') Z'
  have h3 := foldT_comp_fin (n₁ := m) (n₂ := m)
    (A := fun (a : Fin 5) u => 𝒮.fam.N_ker 𝒮.h (a, u) (j, liftSite Z))
    (B := fun a w y => 𝒮.fam.N_ker 𝒮.h (a, w) (j', y))
    (fun a => 𝒮.N_col_absLe 𝒮.h a j (liftSite Z)) (fun a w => 𝒮.N_row_absLe 𝒮.h a j' w)
    (fun a => 𝒮.N_shiftInv m 𝒮.h a j') Z'
  have b1 : AbsLe (fun y' => ∑' p : Fin 4 × LatticeSite,
      𝒮.fam.M_fine 𝒮.h (p.1, p.2) (j, liftSite Z) * 𝒮.fam.M_fine 𝒮.h (p.1, p.2) (j', y')) _ :=
    comp_absLe (A := fun p : Fin 4 × LatticeSite => 𝒮.fam.M_fine 𝒮.h (p.1, p.2) (j, liftSite Z))
      (B := fun p y' => 𝒮.fam.M_fine 𝒮.h (p.1, p.2) (j', y'))
      (AbsLe.fin_prod fun i => 𝒮.M_col_absLe 𝒮.h i j (liftSite Z))
      (fun p => 𝒮.M_row_absLe 𝒮.h p.1 j' p.2) hCL
  have b2 : AbsLe (fun y' => ∑' w, 𝒮.fam.X_ker (𝒮.h + 1) (j, liftSite Z) w *
      𝒮.fam.X_ker (𝒮.h + 1) (j', y') w) _ :=
    comp_absLe (B := fun w y' => 𝒮.fam.X_ker (𝒮.h + 1) (j', y') w)
      (𝒮.X_absLe (𝒮.h + 1) j (liftSite Z)) (fun w => 𝒮.X_col_absLe (𝒮.h + 1) j' w) (opC_pos 𝒮.fam).le
  have b3 : AbsLe (fun y' => ∑' p : Fin 5 × LatticeSite,
      𝒮.fam.N_ker 𝒮.h (p.1, p.2) (j, liftSite Z) * 𝒮.fam.N_ker 𝒮.h (p.1, p.2) (j', y')) _ :=
    comp_absLe (A := fun p : Fin 5 × LatticeSite => 𝒮.fam.N_ker 𝒮.h (p.1, p.2) (j, liftSite Z))
      (B := fun p y' => 𝒮.fam.N_ker 𝒮.h (p.1, p.2) (j', y'))
      (AbsLe.fin_prod fun i => 𝒮.N_col_absLe 𝒮.h i j (liftSite Z))
      (fun p => 𝒮.N_row_absLe 𝒮.h p.1 j' p.2) hC
  have e1 : ∀ f : Fin 4 × TorusSite (m * L), 𝒮.full.kerMf m f (j, Z) * 𝒮.full.kerMf m f (j', Z') =
      foldT (m * L) (fun u => 𝒮.fam.M_fine 𝒮.h (f.1, u) (j, liftSite Z)) f.2 *
        foldT m (fun y => 𝒮.fam.M_fine 𝒮.h (f.1, liftSite f.2) (j', y)) Z' := by
    intro f
    rw [𝒮.kerMf_full_eq m f (j', Z'), show f = (f.1, f.2) from rfl, kerMf_full_transpose]
  have e2 : ∀ w : TorusSite m, 𝒮.full.kerX' m (j, Z) w * 𝒮.full.kerX' m (j', Z') w =
      foldT m (fun w => 𝒮.fam.X_ker (𝒮.h + 1) (j, liftSite Z) w) w *
        foldT m (fun y => 𝒮.fam.X_ker (𝒮.h + 1) (j', y) (liftSite w)) Z' := by
    intro w; rw [𝒮.kerX'_full_eq m (j, Z) w, kerX'_full_transpose]
  have e3 : ∀ s : Fin 5 × TorusSite m, 𝒮.kerN m s (j, Z) * 𝒮.kerN m s (j', Z') =
      foldT m (fun u => 𝒮.fam.N_ker 𝒮.h (s.1, u) (j, liftSite Z)) s.2 *
        foldT m (fun y => 𝒮.fam.N_ker 𝒮.h (s.1, liftSite s.2) (j', y)) Z' := by
    intro s
    rw [show 𝒮.kerN m s (j, Z) = _ from 𝒮.kerN_transpose m s.1 s.2 j Z]; rfl
  simp_rw [e1, e2, e3]
  rw [h1, h2, h3, foldT_add b1 b2, foldT_add (b1.add b2) b3]
  have key : ∀ y', (∑' p : Fin 4 × LatticeSite,
        𝒮.fam.M_fine 𝒮.h (p.1, p.2) (j, liftSite Z) * 𝒮.fam.M_fine 𝒮.h (p.1, p.2) (j', y')) +
      (∑' w, 𝒮.fam.X_ker (𝒮.h + 1) (j, liftSite Z) w * 𝒮.fam.X_ker (𝒮.h + 1) (j', y') w) +
      (∑' p : Fin 5 × LatticeSite,
        𝒮.fam.N_ker 𝒮.h (p.1, p.2) (j, liftSite Z) * 𝒮.fam.N_ker 𝒮.h (p.1, p.2) (j', y')) =
      if j = j' then (if y' = liftSite Z then 1 else 0) else 0 := by
    intro y'
    have := 𝒮.fam.completion_4_7 𝒮.h (j, liftSite Z) (j', y')
    simp_rw [𝒮.fam.completion_4_8_V] at this
    refine this.trans ?_
    simp only [Prod.mk.injEq]
    by_cases hj : j = j'
    · simp [hj, eq_comm]
    · simp [hj]
  rw [foldT_congr key]
  by_cases hj : j = j'
  · subst hj
    simp only [ite_true, Prod.mk.injEq, true_and]
    unfold foldT
    rw [tsum_fold_single, projTorus_lift]
    simp [eq_comm]
  · simp [hj, foldT]

/-- `N_h X_{h+1} = 0` on the torus, `[SharpO4, (4.10)]`. -/
lemma torus_NX (s : Fin 5 × TorusSite m) (y : TorusSite m) :
    ∑ E, 𝒮.kerN m s E * 𝒮.full.kerX' m E y = 0 := by
  have h1 := foldT_comp_fin (n₁ := m) (n₂ := m)
    (A := fun (j : Fin 4) z => 𝒮.fam.N_ker 𝒮.h (s.1, liftSite s.2) (j, z))
    (B := fun j z y => 𝒮.fam.X_ker (𝒮.h + 1) (j, z) y)
    (fun j => 𝒮.N_row_absLe 𝒮.h s.1 j (liftSite s.2)) (fun j z => 𝒮.X_absLe (𝒮.h + 1) j z)
    (fun j => 𝒮.X_shiftInv (𝒮.h + 1) m j) y
  simp_rw [kerX'_full_eq]
  refine h1.trans ?_
  have key : ∀ y', ∑' p : Fin 4 × LatticeSite, 𝒮.fam.N_ker 𝒮.h (s.1, liftSite s.2) (p.1, p.2) *
      𝒮.fam.X_ker (𝒮.h + 1) (p.1, p.2) y' = 0 := fun y' => 𝒮.fam.completion_4_10 𝒮.h (s.1, liftSite s.2) y'
  rw [foldT_congr key]
  simp [foldT]

/-! ### 4. Decay of `N* N` -/

lemma kerN_row_weight (s : Fin 5 × TorusSite m) :
    ∑ E, |𝒮.kerN m s E| * Real.exp (𝒮.fam.m_op * torusL1Dist m s.2 E.2) ≤ 4 * 𝒮.fam.C_M := by
  rw [Fintype.sum_prod_type]
  calc _ ≤ ∑ _j : Fin 4, 𝒮.fam.C_M := Finset.sum_le_sum fun j _ => by
        refine foldT_weighted (A := fun z => 𝒮.fam.N_ker 𝒮.h (s.1, liftSite s.2) (j, z))
          (w := fun y => Real.exp (𝒮.fam.m_op * torusL1Dist m s.2 y))
          (fun y => (Real.exp_pos _).le) fun S => ?_
        refine (Finset.sum_le_sum fun z _ => ?_).trans (N_ker_row 𝒮.fam 𝒮.h s.1 j (liftSite s.2) S)
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
        have := torusL1Dist_projTorus_le (n := m) (liftSite s.2) z
        rw [projTorus_lift] at this
        exact mul_le_mul_of_nonneg_left this 𝒮.fam.hm_op.le
    _ = 4 * 𝒮.fam.C_M := by simp

lemma kerN_col_weight (E : Fin 4 × TorusSite m) :
    ∑ s, |𝒮.kerN m s E| * Real.exp (𝒮.fam.m_op * torusL1Dist m s.2 E.2) ≤ 5 * 𝒮.fam.C_M := by
  obtain ⟨j, Z⟩ := E
  rw [Fintype.sum_prod_type]
  simp_rw [kerN_transpose]
  calc _ ≤ ∑ _a : Fin 5, 𝒮.fam.C_M := Finset.sum_le_sum fun a _ => by
        refine foldT_weighted (w := fun y => Real.exp (𝒮.fam.m_op * torusL1Dist m y Z))
          (fun y => (Real.exp_pos _).le) fun S => ?_
        refine (Finset.sum_le_sum fun z _ => ?_).trans (N_ker_col 𝒮.fam 𝒮.h a j (liftSite Z) S)
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
        have := torusL1Dist_projTorus_le (n := m) z (liftSite Z)
        rw [projTorus_lift] at this
        exact mul_le_mul_of_nonneg_left this 𝒮.fam.hm_op.le
    _ = 5 * 𝒮.fam.C_M := by simp

/-- The matrix `N* N`. -/
noncomputable def gramN (E₁ E₂ : Fin 4 × TorusSite m) : ℝ := ∑ s, 𝒮.kerN m s E₁ * 𝒮.kerN m s E₂

lemma gramN_comm (E₁ E₂ : Fin 4 × TorusSite m) : 𝒮.gramN m E₁ E₂ = 𝒮.gramN m E₂ E₁ :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- `N* N` decays exponentially in the coarse distance. -/
lemma gramN_weight (E : Fin 4 × TorusSite m) :
    ∑ E', |𝒮.gramN m E E'| * Real.exp (𝒮.fam.m_op * torusL1Dist m E.2 E'.2) ≤ opC 𝒮.fam ^ 2 := by
  have hμ := 𝒮.fam.hm_op.le
  have hC := 𝒮.fam.hC_M
  calc ∑ E', |𝒮.gramN m E E'| * Real.exp (𝒮.fam.m_op * torusL1Dist m E.2 E'.2)
      ≤ ∑ E', ∑ s, (|𝒮.kerN m s E| * Real.exp (𝒮.fam.m_op * torusL1Dist m s.2 E.2)) *
          (|𝒮.kerN m s E'| * Real.exp (𝒮.fam.m_op * torusL1Dist m s.2 E'.2)) := by
        refine Finset.sum_le_sum fun E' _ => ?_
        refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun s _ => ?_
        rw [abs_mul, mul_mul_mul_comm, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ hμ
        have := torusL1Dist_tri m E.2 s.2 E'.2
        rwa [torusL1Dist_symm m E.2 s.2] at this
    _ = ∑ s, (|𝒮.kerN m s E| * Real.exp (𝒮.fam.m_op * torusL1Dist m s.2 E.2)) *
          ∑ E', |𝒮.kerN m s E'| * Real.exp (𝒮.fam.m_op * torusL1Dist m s.2 E'.2) := by
        rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ ≤ ∑ s, (|𝒮.kerN m s E| * Real.exp (𝒮.fam.m_op * torusL1Dist m s.2 E.2)) * (4 * 𝒮.fam.C_M) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (𝒮.kerN_row_weight m s)
          (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    _ ≤ (5 * 𝒮.fam.C_M) * (4 * 𝒮.fam.C_M) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (𝒮.kerN_col_weight m E) (by linarith)
    _ ≤ opC 𝒮.fam ^ 2 := by
        have h5 := four_C_M_le_opC 𝒮.fam
        have h4 := 𝒮.four_C_M
        rw [sq]
        exact mul_le_mul h5 h4 (by linarith) (opC_pos 𝒮.fam).le

/-! ### 5. The identity `M* (X q, V - Q q) = X_{h+1} V` -/

lemma blockMean_turn (hL : 6 ≤ L) (hw : ∀ p, 𝒮.spec.b_wt p = smoothL5BumpWeight L p)
    (q : TorusConfig M (m * L)) (g : Fin 8) (w : TorusSite m) :
    𝒮.blockMean m q (coarseTurn m g w) =
      ∑ x, (torusQ smoothL5Profile1D L m w x : ℂ) • M.ρ (q (fineTurn m L g x)) := by
  rw [torusQ_sum_smul hL]
  unfold blockMean blockMatrixMean
  rw [← (Equiv.ofBijective _ (blockOffFun_bijective (L := L) g)).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Equiv.ofBijective_apply, hw, smoothL5BumpWeight_turn, fineTurn_blockPt]
  rfl

/-- The complete kernels satisfy `M* (X q, V - Q q) = X_{h+1} V` on every turned configuration. -/
lemma full_adjoint (hL : 6 ≤ L) (hw : ∀ p, 𝒮.spec.b_wt p = smoothL5BumpWeight L p)
    (V : TorusConfig M m) (q : TorusConfig M (m * L)) (g : Fin 8) (E : Fin 4 × TorusSite m) :
    (∑ f, (𝒮.full.kerMf m f E : ℂ) • 𝒮.full.fineStack m q (g, f)) +
      ∑ w, (𝒮.full.kerX' m E w : ℂ) • (((rowWeight : ℝ) : ℂ) •
        (M.ρ (V (coarseTurn m g w)) - 𝒮.blockMean m q (coarseTurn m g w))) =
      𝒮.full.coarseStack m V (g, E) := by
  have h1 : ∑ f, (𝒮.full.kerMf m f E : ℂ) • 𝒮.full.fineStack m q (g, f) =
      ((rowWeight : ℝ) : ℂ) • ∑ x, ((∑ w, 𝒮.full.kerX' m E w * torusQ smoothL5Profile1D L m w x : ℝ) : ℂ) •
        M.ρ (q (fineTurn m L g x)) := by
    simp_rw [← 𝒮.torus_MX m hL E, ← sum_smul_sum_smul]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    unfold fineStack
    rw [smul_comm]
  have h2 : ∑ w, (𝒮.full.kerX' m E w : ℂ) • 𝒮.blockMean m q (coarseTurn m g w) =
      ∑ x, ((∑ w, 𝒮.full.kerX' m E w * torusQ smoothL5Profile1D L m w x : ℝ) : ℂ) •
        M.ρ (q (fineTurn m L g x)) := by
    simp_rw [𝒮.blockMean_turn m hL hw q g]
    exact sum_smul_sum_smul _ _ _
  rw [h1, ← h2]
  unfold coarseStack
  simp_rw [smul_comm _ ((rowWeight : ℝ) : ℂ), smul_sub, Finset.sum_sub_distrib, ← Finset.smul_sum]
  rw [add_sub_cancel]

end StepModel

end PCMMassGap
