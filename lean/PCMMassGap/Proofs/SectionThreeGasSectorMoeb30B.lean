-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasDefs30B
import Mathlib

/-!
# Sector identity: inclusion and exclusion over the visited sites

`v1.tex` lines 1036-1042 and 1099-1110. The pieces `moeb F J` add up to `F univ`. For `F I = ((1 + E_I)⁻¹ - 1) B_I`
with the restrictions of two matrices, the absolute values of all pieces together are at most the sum over all
paths. So their sum is as small as `E`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

/-- Alternating sums over an interval of finite sets vanish, unless the interval is one point. The sign counts
the elements above the lower end. -/
theorem secw_alt_lower {A : Type*} (I K : Finset A) (hIK : I ⊆ K) :
    ∑ J ∈ K.powerset with I ⊆ J, (-1 : ℝ) ^ (J \ I).card = if I = K then 1 else 0 := by
  have h : ∑ J ∈ K.powerset with I ⊆ J, (-1 : ℝ) ^ (J \ I).card = ∑ T ∈ (K \ I).powerset, (-1 : ℝ) ^ T.card := by
    refine Finset.sum_bij' (fun J _ => J \ I) (fun T _ => I ∪ T) ?_ ?_ ?_ ?_ ?_
    · intro J hJ
      simp only [Finset.mem_filter, Finset.mem_powerset] at hJ ⊢
      exact Finset.sdiff_subset_sdiff hJ.1 subset_rfl
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
      exact ⟨Finset.union_subset hIK (hT.trans Finset.sdiff_subset), Finset.subset_union_left⟩
    · intro J hJ
      simp only [Finset.mem_filter] at hJ
      exact Finset.union_sdiff_of_subset hJ.2
    · intro T hT
      simp only [Finset.mem_powerset] at hT
      exact Finset.union_sdiff_cancel_left (Finset.disjoint_sdiff.mono_right hT)
    · intro J _
      rfl
  rw [h]
  have h2 := congrArg (Int.cast : ℤ → ℝ) (Finset.sum_powerset_neg_one_pow_card (x := K \ I))
  push_cast at h2
  rw [h2]
  have h3 : K \ I = ∅ ↔ I = K := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun h => hIK.antisymm h, fun h => h ▸ subset_rfl⟩
  simp only [h3]

/-- The same with the sign that counts the elements below the upper end. -/
theorem secw_alt_upper {A : Type*} (I K : Finset A) (hIK : I ⊆ K) :
    ∑ J ∈ K.powerset with I ⊆ J, (-1 : ℝ) ^ (K \ J).card = if I = K then 1 else 0 := by
  have h : ∑ J ∈ K.powerset with I ⊆ J, (-1 : ℝ) ^ (K \ J).card = ∑ T ∈ (K \ I).powerset, (-1 : ℝ) ^ T.card := by
    refine Finset.sum_bij' (fun J _ => K \ J) (fun T _ => K \ T) ?_ ?_ ?_ ?_ ?_
    · intro J hJ
      simp only [Finset.mem_filter, Finset.mem_powerset] at hJ ⊢
      exact Finset.sdiff_subset_sdiff subset_rfl hJ.2
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
      refine ⟨Finset.sdiff_subset, fun a ha => Finset.mem_sdiff.mpr ⟨hIK ha, fun haT => ?_⟩⟩
      exact (Finset.mem_sdiff.mp (hT haT)).2 ha
    · intro J hJ
      simp only [Finset.mem_filter, Finset.mem_powerset] at hJ
      exact Finset.sdiff_sdiff_eq_self hJ.1
    · intro T hT
      simp only [Finset.mem_powerset] at hT
      exact Finset.sdiff_sdiff_eq_self (hT.trans Finset.sdiff_subset)
    · intro J _
      rfl
  rw [h]
  have h2 := congrArg (Int.cast : ℤ → ℝ) (Finset.sum_powerset_neg_one_pow_card (x := K \ I))
  push_cast at h2
  rw [h2]
  have h3 : K \ I = ∅ ↔ I = K := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun h => hIK.antisymm h, fun h => h ▸ subset_rfl⟩
  simp only [h3]

/-- The pieces inside `K` add up to the value at `K`. -/
theorem secw_moeb_inv {A : Type*} (F : Finset A → ℝ) (K : Finset A) : ∑ J ∈ K.powerset, moeb F J = F K := by
  unfold moeb
  have h : ∑ J ∈ K.powerset, ∑ I ∈ J.powerset, (-1 : ℝ) ^ (J \ I).card * F I =
      ∑ I ∈ K.powerset, ∑ J ∈ K.powerset with I ⊆ J, (-1 : ℝ) ^ (J \ I).card * F I := by
    refine Finset.sum_comm' fun J I => ?_
    simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun h => ⟨⟨h.1, h.2⟩, h.2.trans h.1⟩, fun h => h.1⟩
  rw [h]
  have h2 : ∀ I ∈ K.powerset, ∑ J ∈ K.powerset with I ⊆ J, (-1 : ℝ) ^ (J \ I).card * F I =
      if I = K then F I else 0 := fun I hI => by
    rw [← Finset.sum_mul, secw_alt_lower I K (Finset.mem_powerset.mp hI)]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq' K.powerset K F]
  simp

/-- Sum of the absolute values of all pieces. -/
noncomputable def secwTot {A : Type*} [Fintype A] (F : Finset A → ℝ) : ℝ := ∑ J, |moeb F J|

/-- The total size is not negative. -/
theorem secw_tot_nonneg {A : Type*} [Fintype A] (F : Finset A → ℝ) : 0 ≤ secwTot F :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Inclusion and exclusion is linear for finite sums with coefficients. -/
theorem secw_moeb_sum_smul {A κ : Type*} (s : Finset κ) (w : κ → ℝ) (F : κ → Finset A → ℝ) (J : Finset A) :
    moeb (fun I => ∑ k ∈ s, w k * F k I) J = ∑ k ∈ s, w k * moeb (F k) J := by
  unfold moeb
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun I _ => by ring

/-- The pieces of the indicator of `S ⊆ I`: one piece at `S`. -/
theorem secw_moeb_ind {A : Type*} (S J : Finset A) :
    moeb (fun I => if S ⊆ I then 1 else 0) J = if S = J then 1 else 0 := by
  unfold moeb
  by_cases h : S ⊆ J
  · rw [← secw_alt_upper S J h, Finset.sum_filter]
    exact Finset.sum_congr rfl fun I _ => by by_cases hSI : S ⊆ I <;> simp [hSI]
  · have hne : S ≠ J := fun h' => h h'.subset
    simp only [hne, ite_false]
    refine Finset.sum_eq_zero fun I hI => ?_
    have hSI : ¬S ⊆ I := fun h' => h (h'.trans (Finset.mem_powerset.mp hI))
    simp [hSI]

/-- A combination of indicators is at most as large as the sum of its coefficients. -/
theorem secw_tot_ind {A κ : Type*} [Fintype A] (s : Finset κ) (w : κ → ℝ) (S : κ → Finset A) :
    secwTot (fun I => ∑ k ∈ s, w k * if S k ⊆ I then 1 else 0) ≤ ∑ k ∈ s, |w k| := by
  unfold secwTot
  calc ∑ J, |moeb (fun I => ∑ k ∈ s, w k * if S k ⊆ I then 1 else 0) J|
      ≤ ∑ J, ∑ k ∈ s, |w k| * if S k = J then 1 else 0 := by
        refine Finset.sum_le_sum fun J _ => ?_
        rw [secw_moeb_sum_smul s w (fun k I => if S k ⊆ I then 1 else 0)]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [secw_moeb_ind, abs_mul]
        split_ifs <;> simp
    _ = ∑ k ∈ s, |w k| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => by simp

/-- Every function is the combination of indicators with its own pieces. -/
theorem secw_moeb_repr {A : Type*} [Fintype A] (F : Finset A → ℝ) (I : Finset A) :
    F I = ∑ J, moeb F J * if J ⊆ I then 1 else 0 := by
  conv_lhs => rw [← secw_moeb_inv F I]
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext J; simp) fun _ _ => rfl

/-- The total size of a product is at most the product of the total sizes. -/
theorem secw_tot_mul {A : Type*} [Fintype A] (F G : Finset A → ℝ) :
    secwTot (fun I => F I * G I) ≤ secwTot F * secwTot G := by
  have h : (fun I => F I * G I) = fun I => ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Finset A × Finset A)),
      moeb F p.1 * moeb G p.2 * if p.1 ∪ p.2 ⊆ I then 1 else 0 := by
    funext I
    conv_lhs => rw [secw_moeb_repr F I, secw_moeb_repr G I, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h1 : p.1 ⊆ I <;> by_cases h2 : p.2 ⊆ I <;> simp [Finset.union_subset_iff, h1, h2]
  rw [h]
  refine (secw_tot_ind _ (fun p : Finset A × Finset A => moeb F p.1 * moeb G p.2) fun p => p.1 ∪ p.2).trans_eq ?_
  unfold secwTot
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  exact Finset.sum_congr rfl fun p _ => abs_mul _ _

/-- The total size of a sum. -/
theorem secw_tot_sum {A κ : Type*} [Fintype A] (s : Finset κ) (F : κ → Finset A → ℝ) :
    secwTot (fun I => ∑ k ∈ s, F k I) ≤ ∑ k ∈ s, secwTot (F k) := by
  unfold secwTot
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun J _ => ?_
  have h := secw_moeb_sum_smul s (fun _ => 1) F J
  simp only [one_mul] at h
  rw [h]
  exact Finset.abs_sum_le_sum_abs _ _

/-- The total size of `-F - G`. -/
theorem secw_tot_neg_sub {A : Type*} [Fintype A] (F G : Finset A → ℝ) :
    secwTot (fun I => -F I - G I) ≤ secwTot F + secwTot G := by
  unfold secwTot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun J _ => ?_
  have h : moeb (fun I => -F I - G I) J = -moeb F J - moeb G J := by
    unfold moeb
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun I _ => by ring
  rw [h]
  exact (abs_sub _ _).trans_eq (by rw [abs_neg])

/-- The total size of one entry of a restricted matrix. -/
theorem secw_tot_cut {A : Type*} [Fintype A] (B : Matrix A A ℝ) (x y : A) :
    secwTot (fun I => cutMat I B x y) ≤ |B x y| := by
  have h : (fun I => cutMat I B x y) =
      fun I => ∑ k ∈ ({()} : Finset Unit), B x y * if ({x, y} : Finset A) ⊆ I then 1 else 0 := by
    funext I
    simp [cutMat, Finset.insert_subset_iff]
  rw [h]
  exact (secw_tot_ind _ (fun _ => B x y) fun _ => {x, y}).trans_eq (by simp)

/-- The total size of the entries of a product of matrices. -/
theorem secw_tot_matmul {A : Type*} [Fintype A] (M N : Finset A → Matrix A A ℝ) (x y : A) :
    secwTot (fun I => (M I * N I) x y) ≤ ∑ z, secwTot (fun I => M I x z) * secwTot (fun I => N I z y) := by
  simp only [Matrix.mul_apply]
  exact (secw_tot_sum _ _).trans (Finset.sum_le_sum fun z _ => secw_tot_mul _ _)

/-- A matrix with row sums below `1` is far from `-1`. -/
theorem secw_unit {A : Type*} [Fintype A] (E : Matrix A A ℝ) {ρ : ℝ} (hρ1 : ρ < 1)
    (hE : ∀ x, ∑ y, |E x y| ≤ ρ) : IsUnit (1 + E).det := by
  refine isUnit_iff_ne_zero.mpr (det_ne_zero_of_sum_row_lt_diag fun k => ?_)
  have h1 : ∑ j ∈ Finset.univ.erase k, ‖(1 + E) k j‖ = ∑ j ∈ Finset.univ.erase k, |E k j| :=
    Finset.sum_congr rfl fun j hj => by
      simp [Matrix.add_apply, (Finset.ne_of_mem_erase hj).symm, Real.norm_eq_abs]
  have h2 := Finset.sum_erase_add Finset.univ (fun j => |E k j|) (Finset.mem_univ k)
  have h3 : 1 - |E k k| ≤ |1 + E k k| := by
    have := abs_sub_abs_le_abs_sub (1 : ℝ) (-E k k)
    rwa [abs_one, abs_neg, sub_neg_eq_add] at this
  rw [h1]
  have h4 : ‖(1 + E) k k‖ = |1 + E k k| := by simp [Real.norm_eq_abs]
  rw [h4]
  linarith [hE k]

/-- The equation `R = - E B - E R` for `R = ((1 + E)⁻¹ - 1) B`. -/
theorem secw_ratio_eq {A : Type*} [Fintype A] (E B : Matrix A A ℝ) (h : IsUnit (1 + E).det) :
    ((1 + E)⁻¹ - 1) * B = -(E * B) - E * (((1 + E)⁻¹ - 1) * B) := by
  have h1 : (1 + E) * (1 + E)⁻¹ = 1 := Matrix.mul_nonsing_inv _ h
  have h2 : (1 + E)⁻¹ + E * (1 + E)⁻¹ = 1 := by rwa [Matrix.add_mul, Matrix.one_mul] at h1
  have h3 : ((1 + E)⁻¹ - 1) = -E - E * ((1 + E)⁻¹ - 1) := by
    have h4 := eq_sub_of_add_eq h2
    rw [Matrix.mul_sub, Matrix.mul_one]
    calc (1 + E)⁻¹ - 1 = 1 - E * (1 + E)⁻¹ - 1 := by rw [← h4]
      _ = -E - (E * (1 + E)⁻¹ - E) := by abel
  conv_lhs => rw [h3, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_assoc]

/-- The sizes of the pieces of `((1 + E_I)⁻¹ - 1) B_I` solve a linear inequality with the sizes of `E`, `B`. -/
theorem secw_ratio_le {A : Type*} [Fintype A] (E B : Matrix A A ℝ) {ρ : ℝ} (hρ1 : ρ < 1)
    (hE : ∀ x, ∑ y, |E x y| ≤ ρ) (x y : A) :
    secwTot (fun I => (((1 + cutMat I E)⁻¹ - 1) * cutMat I B) x y) ≤
      ∑ z, |E x z| * |B z y| +
        ∑ z, |E x z| * secwTot (fun I => (((1 + cutMat I E)⁻¹ - 1) * cutMat I B) z y) := by
  have hu : ∀ I, IsUnit (1 + cutMat I E).det := fun I => secw_unit _ hρ1 fun a =>
    (Finset.sum_le_sum fun b _ => by
      simp only [cutMat, Matrix.of_apply]
      split_ifs
      · exact le_rfl
      · simp).trans (hE a)
  have h : (fun I => (((1 + cutMat I E)⁻¹ - 1) * cutMat I B) x y) = fun I =>
      -(cutMat I E * cutMat I B) x y - (cutMat I E * (((1 + cutMat I E)⁻¹ - 1) * cutMat I B)) x y := by
    funext I
    conv_lhs => rw [secw_ratio_eq _ _ (hu I)]
    rfl
  rw [h]
  refine (secw_tot_neg_sub _ _).trans (add_le_add ?_ ?_)
  · exact (secw_tot_matmul _ _ x y).trans (Finset.sum_le_sum fun z _ =>
      mul_le_mul (secw_tot_cut E x z) (secw_tot_cut B z y) (secw_tot_nonneg _) (abs_nonneg _))
  · exact (secw_tot_matmul _ _ x y).trans (Finset.sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_right (secw_tot_cut E x z) (secw_tot_nonneg _))

/-- Row and column sums of a solution of `N ≤ |E| |B| + |E| N`. -/
theorem secw_solve {A : Type*} [Fintype A] (E B N : Matrix A A ℝ) {ρ a : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hE : ∀ x, ∑ y, |E x y| ≤ ρ) (hE' : ∀ y, ∑ x, |E x y| ≤ ρ)
    (hB : ∀ x, ∑ y, |B x y| ≤ a) (hB' : ∀ y, ∑ x, |B x y| ≤ a)
    (hN : ∀ x y, 0 ≤ N x y) (h : ∀ x y, N x y ≤ ∑ z, |E x z| * |B z y| + ∑ z, |E x z| * N z y) :
    (∀ x, ∑ y, N x y ≤ ρ * a / (1 - ρ)) ∧ ∀ y, ∑ x, N x y ≤ ρ * a / (1 - ρ) := by
  have hpos : 0 < 1 - ρ := by linarith
  constructor
  · intro x₀
    obtain ⟨x, -, hx⟩ := Finset.exists_max_image Finset.univ (fun x => ∑ y, N x y) ⟨x₀, Finset.mem_univ _⟩
    refine (hx x₀ (Finset.mem_univ _)).trans ?_
    have ha : 0 ≤ a := (Finset.sum_nonneg fun y _ => abs_nonneg _).trans (hB x₀)
    have hr0 : 0 ≤ ∑ y, N x y := Finset.sum_nonneg fun y _ => hN x y
    have h1 : ∑ y, N x y ≤ ∑ z, |E x z| * a + ∑ z, |E x z| * ∑ y, N x y := by
      calc ∑ y, N x y ≤ ∑ y, (∑ z, |E x z| * |B z y| + ∑ z, |E x z| * N z y) :=
            Finset.sum_le_sum fun y _ => h x y
        _ = ∑ z, |E x z| * ∑ y, |B z y| + ∑ z, |E x z| * ∑ y, N z y := by
            rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (f := fun y z => |E x z| * N z y)]
            simp only [Finset.mul_sum]
        _ ≤ _ := add_le_add
            (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hB z) (abs_nonneg _))
            (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hx z (Finset.mem_univ _)) (abs_nonneg _))
    rw [← Finset.sum_mul, ← Finset.sum_mul] at h1
    rw [le_div_iff₀ hpos]
    nlinarith [mul_le_mul_of_nonneg_right (hE x) ha, mul_le_mul_of_nonneg_right (hE x) hr0]
  · intro y
    have ha : 0 ≤ a := (Finset.sum_nonneg fun x _ => abs_nonneg _).trans (hB' y)
    have h1 : ∑ x, N x y ≤ ρ * a + ρ * ∑ x, N x y := by
      calc ∑ x, N x y ≤ ∑ x, (∑ z, |E x z| * |B z y| + ∑ z, |E x z| * N z y) :=
            Finset.sum_le_sum fun x _ => h x y
        _ = ∑ z, (∑ x, |E x z|) * |B z y| + ∑ z, (∑ x, |E x z|) * N z y := by
            rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (f := fun x z => |E x z| * N z y)]
            simp only [Finset.sum_mul]
        _ ≤ ∑ z, ρ * |B z y| + ∑ z, ρ * N z y := add_le_add
            (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hE' z) (abs_nonneg _))
            (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hE' z) (hN z y))
        _ ≤ _ := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
            linarith [mul_le_mul_of_nonneg_left (hB' y) hρ]
    rw [le_div_iff₀ hpos]
    linarith

/-- The pieces add up. -/
theorem sec_moeb_sum {A : Type*} [Fintype A] (F : Finset A → ℝ) : ∑ J, moeb F J = F Finset.univ := by
  have h := secw_moeb_inv F Finset.univ
  rwa [Finset.powerset_univ] at h

/-- **All pieces together are small.** -/
theorem sec_moeb_ratio {A : Type*} [Fintype A] (E B : Matrix A A ℝ) {ρ a : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hE : ∀ x, ∑ y, |E x y| ≤ ρ) (hE' : ∀ y, ∑ x, |E x y| ≤ ρ)
    (hB : ∀ x, ∑ y, |B x y| ≤ a) (hB' : ∀ y, ∑ x, |B x y| ≤ a) (z : A → ℝ) :
    ∑ J, ∑ x, ∑ y, |moeb (fun I => (((1 + cutMat I E)⁻¹ - 1) * cutMat I B) x y) J| * (|z x| * |z y|) ≤
      ρ * a / (1 - ρ) * ∑ x, z x ^ 2 := by
  let N : Matrix A A ℝ := Matrix.of fun x y => secwTot fun I => (((1 + cutMat I E)⁻¹ - 1) * cutMat I B) x y
  have hN : ∀ x y, 0 ≤ N x y := fun x y => secw_tot_nonneg _
  obtain ⟨hrow, hcol⟩ := secw_solve E B N hρ hρ1 hE hE' hB hB' hN fun x y => secw_ratio_le E B hρ1 hE x y
  have hsum : ∑ J, ∑ x, ∑ y, |moeb (fun I => (((1 + cutMat I E)⁻¹ - 1) * cutMat I B) x y) J| * (|z x| * |z y|) =
      ∑ x, |z x| * ∑ y, N x y * |z y| := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul]
    change N x y * _ = _
    ring
  rw [hsum]
  have habs : ∀ x y, |N x y| = N x y := fun x y => abs_of_nonneg (hN x y)
  have h := schur_l2_quad_bound N (ρ * a / (1 - ρ)) (fun x => by simpa only [habs] using hrow x)
    (fun y => by simpa only [habs] using hcol y) fun x => |z x|
  simp only [sq_abs] at h
  exact (le_abs_self _).trans h

end PCMMassGap
