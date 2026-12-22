-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSpinsRow30B
import Mathlib

/-!
# Section 3, the gas of one step: the affine rows along moved spins

`affF_short`, `affO_short`: the rows at angle zero are short range combinations of spins. In coarse units the range
is `2 r_* / L + 3`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ContDiff
open Classical

variable {M : PCMGroupRep}

/-! ### 1. The rows at angle zero -/

namespace StepModel

variable {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m]

lemma kerMf_row_one (f : Fin 4 × TorusSite (m * L)) : ∑ E, |𝒮.kerMf m f E| ≤ opC 𝒮.fam := by
  refine (𝒮.kerMf_row m f).trans (div_le_self (opC_pos _).le ?_)
  exact_mod_cast NeZero.one_le

lemma dist_kerX' {rn : ℕ} (hcut : ∀ d : ℝ, 𝒮.cut d ↔ d ≤ (rn : ℝ)) {e : Fin 4 × TorusSite m} {y : TorusSite m}
    (h : 𝒮.kerX' m e y ≠ 0) : torusSiteDist m e.2 y ≤ rn / L := by
  have h1 := 𝒮.kerX'_supp m hcut h
  rw [torusL1Dist_eq_cast] at h1
  have h2 : L * torusSiteDist m e.2 y ≤ rn := by exact_mod_cast h1
  rwa [Nat.le_div_iff_mul_le (NeZero.pos L), mul_comm]

lemma affF_mat (V : TorusConfig M m) (f : FineRow m L) :
    𝒮.fineStack m (baseCfg m V) f - 𝒮.nuOf m (𝒮.coarseStack m V) f =
      (∑ y : TorusSite (m * L), ((rowWeight * 𝒮.kerX m f.2 y : ℝ) : ℂ) •
        M.ρ (V (blockOfFine m L (fineTurn m L f.1 y)))) +
      ∑ p : (Fin 4 × TorusSite m) × TorusSite m,
        ((-(rowWeight * (𝒮.kerMf m f.2 p.1 * 𝒮.kerX' m p.1 p.2)) : ℝ) : ℂ) • M.ρ (V (coarseTurn m f.1 p.2)) := by
  rw [sub_eq_add_neg]
  congr 1
  · simp only [fineStack, baseCfg, Finset.smul_sum, smul_smul, Complex.ofReal_mul]
  · conv_rhs => rw [Fintype.sum_prod_type]
    simp only [nuOf, coarseStack, Finset.smul_sum, smul_smul, Complex.ofReal_mul, Complex.ofReal_neg,
      neg_smul, Finset.sum_neg_distrib]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun Y _ => ?_)
    congr 1; ring

lemma affO_mat (V : TorusConfig M m) (o : ObsRow m) :
    -𝒮.wOf m (𝒮.coarseStack m V) o = ∑ p : (Fin 4 × TorusSite m) × TorusSite m,
      ((-(rowWeight * (𝒮.kerMc m o.2 p.1 * 𝒮.kerX' m p.1 p.2)) : ℝ) : ℂ) • M.ρ (V (coarseTurn m o.1 p.2)) := by
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [wOf, coarseStack, Finset.smul_sum, smul_smul, Complex.ofReal_mul, Complex.ofReal_neg,
    neg_smul, Finset.sum_neg_distrib]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun Y _ => ?_)
  congr 1; ring

lemma affF_short {rn : ℕ} (hcut : ∀ d : ℝ, 𝒮.cut d ↔ d ≤ (rn : ℝ)) (f : FineRow m L) :
    ShortRow 𝒮.T m (fun V => 𝒮.affF m V f) (opC 𝒮.fam + opC 𝒮.fam * opC 𝒮.fam)
      ((opC 𝒮.fam + opC 𝒮.fam * opC 𝒮.fam) * cutTail 𝒮.fam.m_op rn L) (2 * (rn / L) + 3) (refF m f) := by
  have hw0 := rowWeight_pos.le
  have hw1 := rowWeight_le_one
  have hC := (opC_pos 𝒮.fam).le
  have hτ := (cutTail_pos 𝒮.fam.m_op rn L).le
  obtain ⟨h1, h2⟩ := two_stage m (𝒮.kerMf_row_one m f.2) (fun E Y => 𝒮.kerX' m E Y)
    (𝒮.kerX'_row m) (𝒮.kerX'_sum_le m hcut) hC (mul_nonneg hC hτ)
  refine ⟨TorusSite (m * L) ⊕ (Fin 4 × TorusSite m) × TorusSite m, inferInstance,
    Sum.elim (fun y => rowWeight * 𝒮.kerX m f.2 y)
      (fun p => -(rowWeight * (𝒮.kerMf m f.2 p.1 * 𝒮.kerX' m p.1 p.2))),
    Sum.elim (fun y => blockOfFine m L (fineTurn m L f.1 y)) (fun p => coarseTurn m f.1 p.2), ?_, ?_, ?_, ?_⟩
  · intro V a
    change frobInner (𝒮.T a) ((𝒮.fineStack m (baseCfg m V) f - 𝒮.nuOf m (𝒮.coarseStack m V) f) *
      (M.ρ (V (refF m f)))ᴴ) = _
    rw [𝒮.affF_mat m V f, Matrix.add_mul]
    change Extract.pairL (𝒮.T a) _ = _
    rw [map_add, Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (spin_lin _ _ _ _) (spin_lin _ _ _ _)
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, abs_neg]
    refine add_le_add ?_ h1
    calc ∑ y, |rowWeight * 𝒮.kerX m f.2 y| ≤ ∑ y, |𝒮.kerX m f.2 y| :=
          Finset.sum_le_sum fun y _ => by
            rw [abs_mul, abs_of_nonneg hw0]; exact mul_le_of_le_one_left (abs_nonneg _) hw1
      _ ≤ _ := 𝒮.kerX_row m f.2
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_neg_distrib]
    rw [← Finset.mul_sum]
    have h3 := 𝒮.kerX_sum_le m hcut (Nat.cast_nonneg rn) f.2
    have h4 : |rowWeight * ∑ y, 𝒮.kerX m f.2 y| ≤ opC 𝒮.fam * cutTail 𝒮.fam.m_op rn L := by
      rw [abs_mul, abs_of_nonneg hw0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hw1).trans h3
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, add_mul, mul_assoc]
    exact add_le_add h4 h2
  · rintro (y | ⟨E, Y⟩) h
    · simp only [Sum.elim_inl] at h ⊢
      have h3 : 𝒮.kerX m f.2 y ≠ 0 := fun h0 => h (by rw [h0, mul_zero])
      have h4 := 𝒮.kerX_supp m hcut h3
      rw [torusL1Dist_eq_cast] at h4
      have h5 : torusSiteDist (m * L) f.2.2 y ≤ rn := by exact_mod_cast h4
      have h6 := spin_block_dist_div (m := m) (L := L) (fineTurn m L f.1 y) (fineTurn m L f.1 f.2.2)
      unfold fineTurn at h6
      rw [torusSiteDist_squareAct, torusSiteDist_symm (m * L)] at h6
      have h7 : torusSiteDist (m * L) f.2.2 y / L ≤ rn / L := Nat.div_le_div_right h5
      unfold refF fineTurn
      omega
    · simp only [Sum.elim_inr] at h ⊢
      have h3 : 𝒮.kerMf m f.2 E ≠ 0 := fun h0 => h (by rw [h0]; ring)
      have h4 : 𝒮.kerX' m E Y ≠ 0 := fun h0 => h (by rw [h0]; ring)
      have h5 := 𝒮.kerMf_supp m hcut h3
      rw [torusL1Dist_eq_cast] at h5
      have h6 : torusSiteDist (m * L) f.2.2 (blockCorner m L E.2) ≤ rn + L := by exact_mod_cast h5
      have h7 := spin_block_dist_div (m := m) (L := L) f.2.2 (blockCorner m L E.2)
      rw [blockOf_corner] at h7
      have h10 : torusSiteDist (m * L) f.2.2 (blockCorner m L E.2) / L ≤ rn / L + 1 := by
        rw [← Nat.add_div_right rn (NeZero.pos L)]; exact Nat.div_le_div_right h6
      have h8 := 𝒮.dist_kerX' m hcut h4
      unfold refF
      rw [blockOf_turn]
      unfold coarseTurn
      rw [torusSiteDist_squareAct]
      have h9 := torusSiteDist_triangle m Y E.2 (blockOfFine m L f.2.2)
      rw [torusSiteDist_symm m Y E.2, torusSiteDist_symm m E.2 (blockOfFine m L f.2.2)] at h9
      omega

lemma obs_base (V : TorusConfig M m) (Y : TorusSite m) :
    M.ρ (𝒮.spec.proj (𝒮.blockMean m (baseCfg m V) Y)) = M.ρ (V Y) := by
  have h1 : 𝒮.blockMean m (baseCfg m V) Y = M.ρ (V Y) := by
    unfold blockMean blockMatrixMean
    have h2 : ∀ p, readTorusBlock m L Y (baseCfg m V) p = V Y := fun p => by
      rw [readTorusBlock_apply, baseCfg, blockOf_blockPt]
    simp_rw [h2]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, 𝒮.spec.hb_sum, Complex.ofReal_one, one_smul]
  have h2 : frobNormSq (M.ρ (V Y) - M.ρ (V Y)) = 0 := by simp [frobNormSq, frobInner]
  have h3 := 𝒮.spec.proj_nearest (M.ρ (V Y)) ⟨V Y, by rw [h2]; exact pow_pos 𝒮.spec.hδ_pos 2⟩ (V Y)
  rw [h2] at h3
  rw [h1]
  have h4 := le_antisymm h3 (frobNormSq_nonneg _)
  rw [frobNormSq_eq_sum_normSq, Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _] at h4
  ext i j
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).mp
    (h4 j (Finset.mem_univ j)) i (Finset.mem_univ i)
  rw [Complex.normSq_eq_zero, Matrix.sub_apply, sub_eq_zero] at h5
  exact h5.symm

lemma affO_short {rn : ℕ} (hcut : ∀ d : ℝ, 𝒮.cut d ↔ d ≤ (rn : ℝ)) (o : ObsRow m) :
    ShortRow 𝒮.T m (fun V => 𝒮.affO m V o) (opC 𝒮.fam * opC 𝒮.fam)
      (opC 𝒮.fam * opC 𝒮.fam * cutTail 𝒮.fam.m_op rn L) (2 * (rn / L) + 3) (coarseTurn m o.1 o.2) := by
  have hC := (opC_pos 𝒮.fam).le
  have hτ := (cutTail_pos 𝒮.fam.m_op rn L).le
  have hA : ∑ E, |𝒮.kerMc m o.2 E| ≤ opC 𝒮.fam := by
    simp_rw [kerMc_eq]; exact 𝒮.kerX'_col m o.2
  obtain ⟨h1, h2⟩ := two_stage m hA (fun E Y => 𝒮.kerX' m E Y) (𝒮.kerX'_row m) (𝒮.kerX'_sum_le m hcut) hC
    (mul_nonneg hC hτ)
  refine ⟨(Fin 4 × TorusSite m) × TorusSite m, inferInstance,
    fun p => -(rowWeight * (𝒮.kerMc m o.2 p.1 * 𝒮.kerX' m p.1 p.2)), fun p => coarseTurn m o.1 p.2, ?_, ?_, ?_, ?_⟩
  · intro V a
    change frobInner (𝒮.T a) ((((rowWeight : ℝ) : ℂ) • (M.ρ (V (coarseTurn m o.1 o.2)) -
      M.ρ (𝒮.spec.proj (𝒮.blockMean m (baseCfg m V) (coarseTurn m o.1 o.2)))) -
      𝒮.wOf m (𝒮.coarseStack m V) o) * (M.ρ (V (coarseTurn m o.1 o.2)))ᴴ) = _
    rw [𝒮.obs_base m, sub_self, smul_zero, zero_sub, 𝒮.affO_mat m V o]
    exact spin_lin _ _ _ _
  · simp only [abs_neg]; exact h1
  · rw [Finset.sum_neg_distrib, abs_neg, mul_assoc]; exact h2
  · rintro ⟨E, Y⟩ h
    have h3 : 𝒮.kerX' m E o.2 ≠ 0 := fun h0 => h (by simp only [kerMc_eq, h0]; ring)
    have h4 : 𝒮.kerX' m E Y ≠ 0 := fun h0 => h (by simp only [h0]; ring)
    have h5 := 𝒮.dist_kerX' m hcut h3
    have h6 := 𝒮.dist_kerX' m hcut h4
    simp only
    unfold coarseTurn
    rw [torusSiteDist_squareAct]
    have h9 := torusSiteDist_triangle m Y E.2 o.2
    rw [torusSiteDist_symm m Y E.2] at h9
    omega

end StepModel

end PCMMassGap
