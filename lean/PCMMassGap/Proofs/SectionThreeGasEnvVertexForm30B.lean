-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvVertexGeom30B
public import PCMMassGap.Proofs.SectionThreeGasEnvVertexPker30B
import Mathlib

/-!
# Section 3, the gas of one step: the affine rows as explicit combinations, and the field that solves them

* `envv_formF`, `envv_formO`: coefficients and sites of the affine rows, with the sharp range `2 r_* + 3 L`.
* `envv_solve`: for every output field `y` the displacement `P_h y - y_{[x]}` solves all rows up to the tails of the
  kernels.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

namespace StepModel

variable {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m]

/-- Linear part of an affine row for one color, as a function of an output field. -/
noncomputable def linAff (y : TorusSite m → ℝ) : FineRow m L ⊕ ObsRow m → ℝ
  | .inl f => rowWeight * (∑ x, 𝒮.kerX m f.2 x * y (blockOfFine m L (fineTurn m L f.1 x)) -
      ∑ E, 𝒮.kerMf m f.2 E * ∑ Z, 𝒮.kerX' m E Z * y (coarseTurn m f.1 Z))
  | .inr o => -(rowWeight * ∑ E, 𝒮.kerMc m o.2 E * ∑ Z, 𝒮.kerX' m E Z * y (coarseTurn m o.1 Z))

/-- Linear part of a row in the angles, for one color. -/
noncomputable def linAng (ξ : TorusSite (m * L) → ℝ) : FineRow m L ⊕ ObsRow m → ℝ
  | .inl f => rowWeight * ∑ x, 𝒮.kerX m f.2 x * ξ (fineTurn m L f.1 x)
  | .inr o => -(rowWeight * ∑ x, torusQ smoothL5Profile1D L m (coarseTurn m o.1 o.2) x * ξ x)

/-! ### 1. Coefficients of the affine rows -/

/-- Coefficients of a fine row. -/
noncomputable def cofF (f : FineRow m L) : TorusSite (m * L) ⊕ (Fin 4 × TorusSite m) × TorusSite m → ℝ :=
  Sum.elim (fun x => rowWeight * 𝒮.kerX m f.2 x) (fun p => -(rowWeight * (𝒮.kerMf m f.2 p.1 * 𝒮.kerX' m p.1 p.2)))

/-- Output sites of a fine row. -/
noncomputable def sitF (m L : ℕ) [NeZero m] [NeZero L] (f : FineRow m L) :
    TorusSite (m * L) ⊕ (Fin 4 × TorusSite m) × TorusSite m → TorusSite m :=
  Sum.elim (fun x => blockOfFine m L (fineTurn m L f.1 x)) (fun p => coarseTurn m f.1 p.2)

/-- Coefficients of an observation row. -/
noncomputable def cofO (o : ObsRow m) (p : (Fin 4 × TorusSite m) × TorusSite m) : ℝ :=
  -(rowWeight * (𝒮.kerMc m o.2 p.1 * 𝒮.kerX' m p.1 p.2))

/-- Output sites of an observation row. -/
def sitO (m : ℕ) (o : ObsRow m) (p : (Fin 4 × TorusSite m) × TorusSite m) : TorusSite m := coarseTurn m o.1 p.2

variable {r : ℝ} {rn : ℕ} (hcut : ∀ d : ℝ, 𝒮.cut d ↔ d ≤ (rn : ℝ))

include hcut in
lemma envv_cofF_bound (f : FineRow m L) :
    ∑ k, |𝒮.cofF m f k| ≤ 2 * opC 𝒮.fam ^ 2 ∧ |∑ k, 𝒮.cofF m f k| ≤ 2 * opC 𝒮.fam ^ 2 * cutTail 𝒮.fam.m_op rn L := by
  have hw0 := rowWeight_pos.le
  have hw1 := rowWeight_le_one
  have hC := (opC_pos 𝒮.fam).le
  have hC1 := one_le_opC 𝒮.fam
  have hτ := (cutTail_pos 𝒮.fam.m_op rn L).le
  have hsq : opC 𝒮.fam ≤ opC 𝒮.fam ^ 2 := le_self_pow₀ hC1 two_ne_zero
  obtain ⟨h1, h2⟩ := two_stage m (𝒮.kerMf_row_one m f.2) (fun E Y => 𝒮.kerX' m E Y)
    (𝒮.kerX'_row m) (𝒮.kerX'_sum_le m hcut) hC (mul_nonneg hC hτ)
  constructor
  · rw [Fintype.sum_sum_type]
    simp only [cofF, Sum.elim_inl, Sum.elim_inr, abs_neg]
    have h3 : ∑ y, |rowWeight * 𝒮.kerX m f.2 y| ≤ opC 𝒮.fam :=
      (Finset.sum_le_sum fun y _ => by
        rw [abs_mul, abs_of_nonneg hw0]; exact mul_le_of_le_one_left (abs_nonneg _) hw1).trans (𝒮.kerX_row m f.2)
    linarith [add_le_add h3 h1]
  · rw [Fintype.sum_sum_type]
    simp only [cofF, Sum.elim_inl, Sum.elim_inr, Finset.sum_neg_distrib]
    rw [← Finset.mul_sum]
    have h3 := 𝒮.kerX_sum_le m hcut (Nat.cast_nonneg rn) f.2
    have h4 : |rowWeight * ∑ y, 𝒮.kerX m f.2 y| ≤ opC 𝒮.fam * cutTail 𝒮.fam.m_op rn L := by
      rw [abs_mul, abs_of_nonneg hw0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hw1).trans h3
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    have h5 := mul_le_mul_of_nonneg_right hsq hτ
    calc _ ≤ opC 𝒮.fam * cutTail 𝒮.fam.m_op rn L + opC 𝒮.fam * (opC 𝒮.fam * cutTail 𝒮.fam.m_op rn L) := add_le_add h4 h2
      _ ≤ _ := by linarith

include hcut in
lemma envv_cofO_bound (o : ObsRow m) :
    ∑ k, |𝒮.cofO m o k| ≤ 2 * opC 𝒮.fam ^ 2 ∧ |∑ k, 𝒮.cofO m o k| ≤ 2 * opC 𝒮.fam ^ 2 * cutTail 𝒮.fam.m_op rn L := by
  have hC := (opC_pos 𝒮.fam).le
  have hτ := (cutTail_pos 𝒮.fam.m_op rn L).le
  have hA : ∑ E, |𝒮.kerMc m o.2 E| ≤ opC 𝒮.fam := by simp_rw [kerMc_eq]; exact 𝒮.kerX'_col m o.2
  obtain ⟨h1, h2⟩ := two_stage m hA (fun E Y => 𝒮.kerX' m E Y) (𝒮.kerX'_row m) (𝒮.kerX'_sum_le m hcut) hC
    (mul_nonneg hC hτ)
  have h0 : 0 ≤ opC 𝒮.fam ^ 2 := by positivity
  constructor
  · simp only [cofO, abs_neg]
    exact h1.trans (by linarith)
  · simp only [cofO, Finset.sum_neg_distrib, abs_neg]
    refine h2.trans ?_
    have := mul_nonneg h0 hτ
    calc _ = opC 𝒮.fam ^ 2 * cutTail 𝒮.fam.m_op rn L := by ring
      _ ≤ _ := by linarith

include hcut in
/-- Sharp range of a fine row. -/
lemma envv_sitF_dist {f : FineRow m L} {k : TorusSite (m * L) ⊕ (Fin 4 × TorusSite m) × TorusSite m}
    (h : 𝒮.cofF m f k ≠ 0) : L * torusSiteDist m (sitF m L f k) (refF m f) ≤ 2 * rn + 3 * L := by
  rcases k with x | ⟨E, Y⟩
  · simp only [cofF, Sum.elim_inl] at h
    have h3 : 𝒮.kerX m f.2 x ≠ 0 := fun h0 => h (by rw [h0, mul_zero])
    have h4 := 𝒮.kerX_supp m hcut h3
    rw [torusL1Dist_eq_cast] at h4
    have h5 : torusSiteDist (m * L) f.2.2 x ≤ rn := by exact_mod_cast h4
    have h6 := envv_block_dist (fineTurn m L f.1 x) (fineTurn m L f.1 f.2.2)
    have h7 : torusSiteDist (m * L) (fineTurn m L f.1 x) (fineTurn m L f.1 f.2.2) = torusSiteDist (m * L) x f.2.2 :=
      torusSiteDist_squareAct _ _ _ _
    rw [h7, torusSiteDist_symm (m * L) x f.2.2] at h6
    simp only [sitF, Sum.elim_inl, refF]
    omega
  · simp only [cofF, Sum.elim_inr] at h
    have h3 : 𝒮.kerMf m f.2 E ≠ 0 := fun h0 => h (by rw [h0]; ring)
    have h4 : 𝒮.kerX' m E Y ≠ 0 := fun h0 => h (by rw [h0]; ring)
    have h5 := 𝒮.kerMf_supp m hcut h3
    rw [torusL1Dist_eq_cast] at h5
    have h6 : torusSiteDist (m * L) f.2.2 (blockCorner m L E.2) ≤ rn + L := by exact_mod_cast h5
    have h7 := envv_block_dist f.2.2 (blockCorner m L E.2)
    rw [blockOf_corner] at h7
    have h8 := 𝒮.kerX'_supp m hcut h4
    rw [torusL1Dist_eq_cast] at h8
    have h8' : L * torusSiteDist m E.2 Y ≤ rn := by exact_mod_cast h8
    simp only [sitF, Sum.elim_inr, refF]
    rw [blockOf_turn]
    unfold coarseTurn
    rw [torusSiteDist_squareAct]
    have h9 := torusSiteDist_triangle m Y E.2 (blockOfFine m L f.2.2)
    rw [torusSiteDist_symm m Y E.2, torusSiteDist_symm m E.2 (blockOfFine m L f.2.2)] at h9
    have h10 := Nat.mul_le_mul_left L h9
    rw [Nat.mul_add] at h10
    omega

include hcut in
/-- Sharp range of an observation row. -/
lemma envv_sitO_dist {o : ObsRow m} {k : (Fin 4 × TorusSite m) × TorusSite m} (h : 𝒮.cofO m o k ≠ 0) :
    L * torusSiteDist m (sitO m o k) (coarseTurn m o.1 o.2) ≤ 2 * rn + 3 * L := by
  obtain ⟨E, Y⟩ := k
  simp only [cofO] at h
  have h3 : 𝒮.kerX' m E o.2 ≠ 0 := fun h0 => h (by simp only [kerMc_eq, h0]; ring)
  have h4 : 𝒮.kerX' m E Y ≠ 0 := fun h0 => h (by rw [h0]; ring)
  have h5 := 𝒮.kerX'_supp m hcut h3
  have h6 := 𝒮.kerX'_supp m hcut h4
  rw [torusL1Dist_eq_cast] at h5 h6
  have h5' : L * torusSiteDist m E.2 o.2 ≤ rn := by exact_mod_cast h5
  have h6' : L * torusSiteDist m E.2 Y ≤ rn := by exact_mod_cast h6
  simp only [sitO]
  unfold coarseTurn
  rw [torusSiteDist_squareAct]
  have h9 := torusSiteDist_triangle m Y E.2 o.2
  rw [torusSiteDist_symm m Y E.2] at h9
  have h10 := Nat.mul_le_mul_left L h9
  rw [Nat.mul_add] at h10
  omega

lemma envv_affF_form (V : TorusConfig M m) (f : FineRow m L) (a : Fin M.dim) :
    𝒮.affF m V f a = ∑ k, 𝒮.cofF m f k * frobInner (𝒮.T a) (M.ρ (V (sitF m L f k)) * (M.ρ (V (refF m f)))ᴴ) := by
  change frobInner (𝒮.T a) ((𝒮.fineStack m (baseCfg m V) f - 𝒮.nuOf m (𝒮.coarseStack m V) f) *
    (M.ρ (V (refF m f)))ᴴ) = _
  rw [𝒮.affF_mat m V f, Matrix.add_mul]
  change Extract.pairL (𝒮.T a) _ = _
  rw [map_add, Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (spin_lin _ _ _ _) (spin_lin _ _ _ _)

lemma envv_affO_form (V : TorusConfig M m) (o : ObsRow m) (a : Fin M.dim) :
    𝒮.affO m V o a =
      ∑ k, 𝒮.cofO m o k * frobInner (𝒮.T a) (M.ρ (V (sitO m o k)) * (M.ρ (V (coarseTurn m o.1 o.2)))ᴴ) := by
  change frobInner (𝒮.T a) ((((rowWeight : ℝ) : ℂ) • (M.ρ (V (coarseTurn m o.1 o.2)) -
    M.ρ (𝒮.spec.proj (𝒮.blockMean m (baseCfg m V) (coarseTurn m o.1 o.2)))) -
    𝒮.wOf m (𝒮.coarseStack m V) o) * (M.ρ (V (coarseTurn m o.1 o.2)))ᴴ) = _
  rw [𝒮.obs_base m, sub_self, smul_zero, zero_sub, 𝒮.affO_mat m V o]
  exact spin_lin _ _ _ _

lemma envv_linAff_F (y : TorusSite m → ℝ) (f : FineRow m L) :
    𝒮.linAff m y (.inl f) = ∑ k, 𝒮.cofF m f k * y (sitF m L f k) := by
  have h2 : ∑ p : (Fin 4 × TorusSite m) × TorusSite m,
      -(rowWeight * (𝒮.kerMf m f.2 p.1 * 𝒮.kerX' m p.1 p.2)) * y (coarseTurn m f.1 p.2) =
      ∑ E, ∑ Z, -(rowWeight * (𝒮.kerMf m f.2 E * 𝒮.kerX' m E Z)) * y (coarseTurn m f.1 Z) := Fintype.sum_prod_type _
  rw [Fintype.sum_sum_type]
  simp only [linAff, cofF, sitF, Sum.elim_inl, Sum.elim_inr]
  rw [h2, mul_sub, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun x _ => by ring
  · refine Finset.sum_congr rfl fun E _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun Z _ => by ring

lemma envv_linAff_O (y : TorusSite m → ℝ) (o : ObsRow m) :
    𝒮.linAff m y (.inr o) = ∑ k, 𝒮.cofO m o k * y (sitO m o k) := by
  have h2 : ∑ p : (Fin 4 × TorusSite m) × TorusSite m,
      -(rowWeight * (𝒮.kerMc m o.2 p.1 * 𝒮.kerX' m p.1 p.2)) * y (coarseTurn m o.1 p.2) =
      ∑ E, ∑ Z, -(rowWeight * (𝒮.kerMc m o.2 E * 𝒮.kerX' m E Z)) * y (coarseTurn m o.1 Z) := Fintype.sum_prod_type _
  simp only [linAff, cofO, sitO]
  rw [h2, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun Z _ => by ring

/-! ### 2. The field that solves the rows -/

/-- The displacement `P_h y - y_{[x]}`. -/
noncomputable def solAng (y : TorusSite m → ℝ) (x : TorusSite (m * L)) : ℝ :=
  ∑ Y, 𝒮.kerP m x Y * y Y - y (blockOfFine m L x)

/-- Coefficients of the error of a fine row at the solution. -/
noncomputable def errF (e : Fin 4 × TorusSite (m * L)) (Z : TorusSite m) : ℝ :=
  ∑ x, 𝒮.kerX m e x * 𝒮.kerP m x Z - ∑ E, 𝒮.kerMf m e E * 𝒮.kerX' m E Z

/-- Coefficients of the error of an observation row at the solution. -/
noncomputable def errO (w Z : TorusSite m) : ℝ :=
  ∑ x, torusQ smoothL5Profile1D L m w x * 𝒮.kerP m x Z - ((if w = Z then 1 else 0) -
    ∑ E, 𝒮.kerX' m E w * 𝒮.kerX' m E Z)

lemma envv_two_diff {ι κ : Type*} [Fintype ι] [Fintype κ] {A A' : ι → ℝ} {B B' : ι → κ → ℝ} {a α b β : ℝ}
    (hA' : ∑ i, |A' i| ≤ a) (hA : ∑ i, |A i - A' i| ≤ α) (hB : ∀ i, ∑ k, |B i k| ≤ b)
    (hB' : ∀ i, ∑ k, |B i k - B' i k| ≤ β) (hb : 0 ≤ b) (hβ : 0 ≤ β) :
    ∑ k, |∑ i, A i * B i k - ∑ i, A' i * B' i k| ≤ α * b + a * β := by
  calc _ ≤ ∑ k, ∑ i, (|A i - A' i| * |B i k| + |A' i| * |B i k - B' i k|) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [← abs_mul, ← abs_mul]
        refine le_trans (le_of_eq ?_) (abs_add_le _ _)
        congr 1; ring
    _ = ∑ i, (|A i - A' i| * ∑ k, |B i k| + |A' i| * ∑ k, |B i k - B' i k|) := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ∑ i, (|A i - A' i| * b + |A' i| * β) := Finset.sum_le_sum fun i _ =>
        add_le_add (mul_le_mul_of_nonneg_left (hB i) (abs_nonneg _)) (mul_le_mul_of_nonneg_left (hB' i) (abs_nonneg _))
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right hA hb) (mul_le_mul_of_nonneg_right hA' hβ)

include hcut in
lemma envv_errF_le (hL : 6 ≤ L) (e : Fin 4 × TorusSite (m * L)) :
    ∑ Z, |𝒮.errF m e Z| ≤ 3 * opC 𝒮.fam ^ 2 * (1 + 𝒮.fam.C0) * cutTail 𝒮.fam.m_op rn L := by
  have hC := (opC_pos 𝒮.fam).le
  have hC1 := one_le_opC 𝒮.fam
  have hC0 := 𝒮.fam.hC0
  have hτ := (cutTail_pos 𝒮.fam.m_op rn L).le
  have hsq : opC 𝒮.fam ≤ opC 𝒮.fam ^ 2 := le_self_pow₀ hC1 two_ne_zero
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have h1 := envv_two_diff (𝒮.full.kerX_row m e) (𝒮.kerX_tail m hcut (Nat.cast_nonneg rn) e)
    (fun x => 𝒮.envv_P_row m x) (fun x => by simp : ∀ x, ∑ Z, |𝒮.kerP m x Z - 𝒮.kerP m x Z| ≤ 0) hC0 le_rfl
  have h2 := envv_two_diff (𝒮.full.kerMf_row_one m e)
    ((𝒮.kerMf_row_tail m hcut e).trans (mul_le_mul_of_nonneg_right (div_le_self hC hL1) hτ))
    (𝒮.kerX'_row m) (𝒮.kerX'_tail m hcut) hC (mul_nonneg hC hτ)
  have h3 : ∀ Z, 𝒮.errF m e Z = (∑ x, 𝒮.kerX m e x * 𝒮.kerP m x Z - ∑ x, 𝒮.full.kerX m e x * 𝒮.kerP m x Z) -
      (∑ E, 𝒮.kerMf m e E * 𝒮.kerX' m E Z - ∑ E, 𝒮.full.kerMf m e E * 𝒮.full.kerX' m E Z) := fun Z => by
    unfold errF; rw [𝒮.envv_XP m hL]; ring
  calc ∑ Z, |𝒮.errF m e Z| ≤ opC 𝒮.fam * cutTail 𝒮.fam.m_op rn L * 𝒮.fam.C0 + opC 𝒮.full.fam * 0 +
        (opC 𝒮.fam * cutTail 𝒮.fam.m_op rn L * opC 𝒮.fam +
          opC 𝒮.full.fam * (opC 𝒮.fam * cutTail 𝒮.fam.m_op rn L)) := by
        simp_rw [h3]
        refine (Finset.sum_le_sum fun Z _ => abs_sub _ _).trans ?_
        rw [Finset.sum_add_distrib]
        exact add_le_add h1 h2
    _ = (opC 𝒮.fam * 𝒮.fam.C0 + 2 * opC 𝒮.fam ^ 2) * cutTail 𝒮.fam.m_op rn L := by
        rw [show opC 𝒮.full.fam = opC 𝒮.fam from rfl]
        ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hτ
        nlinarith [mul_le_mul_of_nonneg_right hsq hC0, mul_nonneg (sq_nonneg (opC 𝒮.fam)) hC0]

include hcut in
lemma envv_errO_le (hL : 6 ≤ L) (w : TorusSite m) :
    ∑ Z, |𝒮.errO m w Z| ≤ 3 * opC 𝒮.fam ^ 2 * (1 + 𝒮.fam.C0) * cutTail 𝒮.fam.m_op rn L := by
  have hC := (opC_pos 𝒮.fam).le
  have hC0 := 𝒮.fam.hC0
  have hτ := (cutTail_pos 𝒮.fam.m_op rn L).le
  have h2 := envv_two_diff (𝒮.full.kerX'_col m w) (𝒮.kerX'_col_tail m hcut w)
    (𝒮.kerX'_row m) (𝒮.kerX'_tail m hcut) hC (mul_nonneg hC hτ)
  have h3 : ∀ Z, 𝒮.errO m w Z = ∑ E, 𝒮.kerX' m E w * 𝒮.kerX' m E Z - ∑ E, 𝒮.full.kerX' m E w * 𝒮.full.kerX' m E Z :=
    fun Z => by unfold errO; rw [𝒮.envv_QP m hL]; ring
  simp_rw [h3]
  refine h2.trans ?_
  change opC 𝒮.fam * cutTail 𝒮.fam.m_op rn L * opC 𝒮.fam + opC 𝒮.fam * (opC 𝒮.fam * cutTail 𝒮.fam.m_op rn L) ≤ _
  have h4 : 0 ≤ opC 𝒮.fam ^ 2 * cutTail 𝒮.fam.m_op rn L := by positivity
  have h5 : 0 ≤ opC 𝒮.fam ^ 2 * cutTail 𝒮.fam.m_op rn L * 𝒮.fam.C0 := by positivity
  nlinarith

/-- **The fine field `P_h y` solves the fine rows** up to the tails. -/
lemma envv_solve_F (hL : 6 ≤ L) (hhist : 𝒮.fam.C_hist / (𝒮.fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (y : TorusSite m → ℝ) (f : FineRow m L) : 𝒮.linAng m (𝒮.solAng m y) (.inl f) + 𝒮.linAff m y (.inl f) =
      ∑ Z, rowWeight * 𝒮.errF m f.2 Z * y (coarseTurn m f.1 Z) := by
  have h1 : ∀ x, 𝒮.solAng m y (fineTurn m L f.1 x) =
      ∑ Z, 𝒮.kerP m x Z * y (coarseTurn m f.1 Z) - y (blockOfFine m L (fineTurn m L f.1 x)) := fun x => by
    unfold solAng
    rw [← (Equiv.ofBijective _ (coarseTurn_bijective m f.1)).sum_comp fun Y => 𝒮.kerP m (fineTurn m L f.1 x) Y * y Y]
    simp only [Equiv.ofBijective_apply, 𝒮.envv_P_turn m hL hhist]
  simp only [linAng, linAff, h1]
  rw [← mul_add]
  simp_rw [mul_sub, Finset.sum_sub_distrib, mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  unfold errF
  simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun Z x => 𝒮.kerX m f.2 x * 𝒮.kerP m x Z * y (coarseTurn m f.1 Z)),
    Finset.sum_comm (f := fun Z E => 𝒮.kerMf m f.2 E * 𝒮.kerX' m E Z * y (coarseTurn m f.1 Z))]
  simp_rw [mul_assoc]
  ring

/-- **The fine field `P_h y` solves the observation rows** up to the tails. -/
lemma envv_solve_O (hL : 6 ≤ L) (hhist : 𝒮.fam.C_hist / (𝒮.fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (y : TorusSite m → ℝ) (o : ObsRow m) : 𝒮.linAng m (𝒮.solAng m y) (.inr o) + 𝒮.linAff m y (.inr o) =
      ∑ Z, -(rowWeight * 𝒮.errO m o.2 Z) * y (coarseTurn m o.1 Z) := by
  have h1 : ∀ x, 𝒮.solAng m y (fineTurn m L o.1 x) =
      ∑ Z, 𝒮.kerP m x Z * y (coarseTurn m o.1 Z) - y (coarseTurn m o.1 (blockOfFine m L x)) := fun x => by
    unfold solAng
    rw [← (Equiv.ofBijective _ (coarseTurn_bijective m o.1)).sum_comp fun Y => 𝒮.kerP m (fineTurn m L o.1 x) Y * y Y,
      blockOf_turn]
    simp only [Equiv.ofBijective_apply, 𝒮.envv_P_turn m hL hhist]
  have h2 : ∑ x, torusQ smoothL5Profile1D L m (coarseTurn m o.1 o.2) x * 𝒮.solAng m y x =
      ∑ x, torusQ smoothL5Profile1D L m o.2 x * ∑ Z, 𝒮.kerP m x Z * y (coarseTurn m o.1 Z) - y (coarseTurn m o.1 o.2) := by
    rw [← (Equiv.ofBijective _ (fineTurn_bijective m L o.1)).sum_comp]
    simp only [Equiv.ofBijective_apply, vac_torusQ_turn hL, h1, mul_sub, Finset.sum_sub_distrib]
    congr 1
    refine (torusQ_apply_eq hL m o.2 fun x => y (coarseTurn m o.1 (blockOfFine m L x))).trans ?_
    change ∑ p, smoothL5BumpWeight L p * y (coarseTurn m o.1 (blockOfFine m L (blockPt m L o.2 p))) = _
    simp only [blockOf_blockPt]
    rw [← Finset.sum_mul, smoothL5BumpWeight_sum L hL, one_mul]
  simp only [linAng, linAff, h2]
  have h3 : ∀ Z, -(rowWeight * 𝒮.errO m o.2 Z) * y (coarseTurn m o.1 Z) =
      -(rowWeight * (𝒮.errO m o.2 Z * y (coarseTurn m o.1 Z))) := fun Z => by ring
  simp_rw [h3]
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← neg_add, ← mul_add]
  congr 2
  unfold errO
  simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, kerMc_eq]
  rw [Finset.sum_comm (f := fun Z x => torusQ smoothL5Profile1D L m o.2 x * 𝒮.kerP m x Z * y (coarseTurn m o.1 Z)),
    Finset.sum_comm (f := fun Z E => 𝒮.kerX' m E o.2 * 𝒮.kerX' m E Z * y (coarseTurn m o.1 Z))]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [mul_assoc]
  ring

end StepModel

end PCMMassGap
