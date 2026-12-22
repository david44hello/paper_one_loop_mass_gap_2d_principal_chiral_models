-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactAng30B
import Mathlib

/-!
# Section 3, the gas of one step: transport of the quadratic and the determinant letters

These letters are inclusion and exclusion sums of matrices that are cut to a set `I` of sites. Such a matrix
expression depends on the entries on `I` only.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

/-! ### 1. Matrices cut to a set -/

section Cut

variable {A A' : Type*} [Fintype A] [Fintype A'] [DecidableEq A] [DecidableEq A']

/-- `(1 + E)⁻¹ - 1` for the submatrix on `I`. -/
noncomputable def exa_cutInv (I : Finset A) (E : Matrix A A ℝ) : Matrix {z // z ∈ I} {z // z ∈ I} ℝ :=
  (1 + Matrix.of fun a b : {z // z ∈ I} => E a.1 b.1)⁻¹ - 1

/-- Submatrix on `I`. -/
def exa_sub (I : Finset A) (E : Matrix A A ℝ) : Matrix {z // z ∈ I} {z // z ∈ I} ℝ :=
  Matrix.of fun a b => E a.1 b.1

lemma exa_cutInv_apply (I : Finset A) (E : Matrix A A ℝ) (x : A) {z : A} (hz : z ∈ I) :
    ((1 + cutMat I E)⁻¹ - 1) x z = if hx : x ∈ I then exa_cutInv I E ⟨x, hx⟩ ⟨z, hz⟩ else 0 := by
  let e : {z // z ∈ I} ⊕ {z // z ∉ I} ≃ A := Equiv.sumCompl fun z => z ∈ I
  let B : Matrix {z // z ∈ I} {z // z ∈ I} ℝ := 1 + Matrix.of fun a b : {z // z ∈ I} => E a.1 b.1
  have h1 : (1 + cutMat I E).submatrix e e = Matrix.fromBlocks B 0 0 (1 : Matrix {z // z ∉ I} {z // z ∉ I} ℝ) := by
    ext a b
    rcases a with a | a <;> rcases b with b | b
    · change (1 + cutMat I E) a.1 b.1 = B a b
      simp only [B, Matrix.add_apply, cutMat, Matrix.of_apply, Matrix.one_apply, a.2, b.2, and_self, if_true,
        Subtype.ext_iff]
    · have hne : a.1 ≠ b.1 := fun h => b.2 (h ▸ a.2)
      simp [e, cutMat, Matrix.one_apply, b.2, hne]
    · have hne : a.1 ≠ b.1 := fun h => a.2 (h ▸ b.2)
      simp [e, cutMat, Matrix.one_apply, a.2, hne]
    · simp [e, cutMat, Matrix.one_apply, a.2, Subtype.ext_iff]
  have h2 : ∀ a b, (1 + cutMat I E)⁻¹ (e a) (e b) =
      (Matrix.fromBlocks B 0 0 (1 : Matrix {z // z ∉ I} {z // z ∉ I} ℝ))⁻¹ a b := by
    intro a b
    rw [← h1, Matrix.inv_submatrix_equiv]; rfl
  have h3 : ∀ a : {z // z ∈ I} ⊕ {z // z ∉ I}, (Matrix.fromBlocks B 0 0 (1 : Matrix {z // z ∉ I} {z // z ∉ I} ℝ))⁻¹ a
      (.inl ⟨z, hz⟩) = Sum.elim (fun a => B⁻¹ a ⟨z, hz⟩) (fun _ => 0) a := by
    intro a
    by_cases hB : IsUnit B
    · rw [Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _ (by simp [hB])]
      rcases a with a | a <;> simp
    · have hdet : ¬IsUnit B.det := fun h => hB ((Matrix.isUnit_iff_isUnit_det _).2 h)
      have hdet' : ¬IsUnit (Matrix.fromBlocks B 0 0 (1 : Matrix {z // z ∉ I} {z // z ∉ I} ℝ)).det := by
        rwa [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet', Matrix.nonsing_inv_apply_not_isUnit _ hdet]
      rcases a with a | a <;> rfl
  have hez : e (.inl ⟨z, hz⟩) = z := rfl
  by_cases hx : x ∈ I
  · rw [dite_eq_left hx]
    have h4 := (h2 (.inl ⟨x, hx⟩) (.inl ⟨z, hz⟩)).trans (h3 _)
    rw [hez, show e (.inl ⟨x, hx⟩) = x from rfl] at h4
    rw [Matrix.sub_apply, h4]
    unfold exa_cutInv
    rw [Matrix.sub_apply]
    congr 1
    simp [Matrix.one_apply]
  · rw [dite_eq_right hx]
    have h4 := (h2 (.inr ⟨x, hx⟩) (.inl ⟨z, hz⟩)).trans (h3 _)
    rw [hez, show e (.inr ⟨x, hx⟩) = x from rfl] at h4
    have hne : x ≠ z := fun h => hx (h ▸ hz)
    rw [Matrix.sub_apply, h4, Matrix.one_apply, ite_eq_right hne]
    simp

lemma exa_ratio_apply (I : Finset A) (E Q : Matrix A A ℝ) (x y : A) :
    (((1 + cutMat I E)⁻¹ - 1) * cutMat I Q) x y =
      if h : x ∈ I ∧ y ∈ I then (exa_cutInv I E * exa_sub I Q) ⟨x, h.1⟩ ⟨y, h.2⟩ else 0 := by
  have h1 : (((1 + cutMat I E)⁻¹ - 1) * cutMat I Q) x y =
      ∑ z : {z // z ∈ I}, ((1 + cutMat I E)⁻¹ - 1) x z.1 * cutMat I Q z.1 y := by
    rw [Matrix.mul_apply, Finset.sum_coe_sort I fun z => ((1 + cutMat I E)⁻¹ - 1) x z * cutMat I Q z y]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
    simp [cutMat, hz]
  rw [h1]
  by_cases h : x ∈ I ∧ y ∈ I
  · rw [dite_eq_left h, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [exa_cutInv_apply I E x z.2, dite_eq_left h.1]
    simp [cutMat, exa_sub, z.2, h.2]
  · rw [dite_eq_right h]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hx : x ∈ I
    · have hy : y ∉ I := fun hy => h ⟨hx, hy⟩
      simp [cutMat, hy]
    · rw [exa_cutInv_apply I E x z.2, dite_eq_right hx, zero_mul]

lemma exa_trace_apply (I : Finset A) (E Q : Matrix A A ℝ) :
    (cutMat I Q * ((1 + cutMat I E)⁻¹ - 1)).trace = (exa_sub I Q * exa_cutInv I E).trace := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  have hz : ∀ x z, z ∉ I → cutMat I Q x z * ((1 + cutMat I E)⁻¹ - 1) z x = 0 := fun x z hz => by
    simp [cutMat, hz]
  have h1 : ∑ x, ∑ z, cutMat I Q x z * ((1 + cutMat I E)⁻¹ - 1) z x =
      ∑ x ∈ I, ∑ z ∈ I, cutMat I Q x z * ((1 + cutMat I E)⁻¹ - 1) z x := by
    symm
    refine (Finset.sum_congr rfl fun x _ => Finset.sum_subset (Finset.subset_univ _) fun z _ h => hz x z h).trans ?_
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => Finset.sum_eq_zero fun z _ => ?_
    simp [cutMat, hx]
  rw [h1, ← Finset.sum_coe_sort I]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_coe_sort I]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [exa_cutInv_apply I E z.1 x.2, dite_eq_left z.2]
  simp [cutMat, exa_sub, x.2, z.2]

variable {F : A → A'} {I : Finset A} (hF : ∀ a ∈ I, ∀ b ∈ I, F a = F b → a = b)

/-- The bijection of `I` with its image. -/
noncomputable def exa_imgEquiv (hF : ∀ a ∈ I, ∀ b ∈ I, F a = F b → a = b) : {z // z ∈ I} ≃ {z // z ∈ I.image F} :=
  Equiv.ofBijective (fun a => ⟨F a.1, Finset.mem_image_of_mem F a.2⟩)
    ⟨fun a b hab => Subtype.ext (hF _ a.2 _ b.2 (congrArg Subtype.val hab)), fun b => by
      obtain ⟨w, hw, hwb⟩ := Finset.mem_image.1 b.2
      exact ⟨⟨w, hw⟩, Subtype.ext hwb⟩⟩

variable {E Q : Matrix A A ℝ} {E' Q' : Matrix A' A' ℝ} (hE : ∀ a ∈ I, ∀ b ∈ I, E' (F a) (F b) = E a b)
  (hQ : ∀ a ∈ I, ∀ b ∈ I, Q' (F a) (F b) = Q a b)
include hE

lemma exa_cutInv_tr (a b : {z // z ∈ I}) :
    exa_cutInv (I.image F) E' (exa_imgEquiv hF a) (exa_imgEquiv hF b) = exa_cutInv I E a b := by
  unfold exa_cutInv
  rw [Matrix.sub_apply, Matrix.sub_apply]
  congr 1
  · refine (exa_inv_equiv (exa_imgEquiv hF) (1 + Matrix.of fun a b : {z // z ∈ I} => E a.1 b.1)
      (1 + Matrix.of fun a b : {z // z ∈ I.image F} => E' a.1 b.1) (fun a b => ?_) a b).symm
    simp only [Matrix.add_apply, Matrix.of_apply, Matrix.one_apply, (exa_imgEquiv hF).injective.eq_iff]
    exact congrArg _ (hE a.1 a.2 b.1 b.2).symm
  · simp only [Matrix.one_apply, (exa_imgEquiv hF).injective.eq_iff]

include hQ

include hF in
lemma exa_ratio_tr {x y : A} (hx : F x ∈ I.image F ↔ x ∈ I) (hy : F y ∈ I.image F ↔ y ∈ I) :
    (((1 + cutMat (I.image F) E')⁻¹ - 1) * cutMat (I.image F) Q') (F x) (F y) =
      (((1 + cutMat I E)⁻¹ - 1) * cutMat I Q) x y := by
  rw [exa_ratio_apply, exa_ratio_apply]
  by_cases h : x ∈ I ∧ y ∈ I
  · rw [dite_eq_left h, dite_eq_left ⟨hx.2 h.1, hy.2 h.2⟩, Matrix.mul_apply, Matrix.mul_apply,
      ← (exa_imgEquiv hF).sum_comp]
    refine Finset.sum_congr rfl fun z _ => ?_
    exact congrArg₂ (· * ·) (exa_cutInv_tr hF hE ⟨x, h.1⟩ z) (hQ z.1 z.2 y h.2)
  · rw [dite_eq_right h, dite_eq_right fun h' => h ⟨hx.1 h'.1, hy.1 h'.2⟩]

include hF in
lemma exa_trace_tr :
    (cutMat (I.image F) Q' * ((1 + cutMat (I.image F) E')⁻¹ - 1)).trace =
      (cutMat I Q * ((1 + cutMat I E)⁻¹ - 1)).trace := by
  rw [exa_trace_apply, exa_trace_apply]
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  rw [← (exa_imgEquiv hF).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← (exa_imgEquiv hF).sum_comp]
  refine Finset.sum_congr rfl fun z _ => ?_
  exact congrArg₂ (· * ·) (hQ x.1 x.2 z.1 z.2) (exa_cutInv_tr hF hE z x)

end Cut

/-- Inclusion and exclusion along an injective map. -/
lemma exa_moeb_tr {A A' : Type*} [DecidableEq A'] {F : A → A'} {J : Finset A} (hF : ∀ a ∈ J, ∀ b ∈ J, F a = F b → a = b)
    {f : Finset A → ℝ} {f' : Finset A' → ℝ} (h : ∀ I ⊆ J, f' (I.image F) = f I) :
    moeb f' (J.image F) = moeb f J := by
  unfold moeb
  symm
  refine Finset.sum_bij (fun I _ => I.image F) (fun I hI => ?_) (fun I hI I' hI' hII => ?_) (fun I' hI' => ?_)
    (fun I hI => ?_)
  · exact Finset.mem_powerset.2 (Finset.image_subset_image (Finset.mem_powerset.1 hI))
  · have key : ∀ I I' : Finset A, I ⊆ J → I' ⊆ J → I.image F = I'.image F → I ⊆ I' := by
      intro I I' hI hI' hII a ha
      obtain ⟨b, hb, hab⟩ := Finset.mem_image.1 (hII ▸ Finset.mem_image_of_mem F ha)
      rwa [← hF b (hI' hb) a (hI ha) hab]
    exact Finset.Subset.antisymm (key _ _ (Finset.mem_powerset.1 hI) (Finset.mem_powerset.1 hI') hII)
      (key _ _ (Finset.mem_powerset.1 hI') (Finset.mem_powerset.1 hI) hII.symm)
  · refine ⟨J.filter fun a => F a ∈ I', Finset.mem_powerset.2 (Finset.filter_subset _ _), ?_⟩
    ext b
    rw [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact (Finset.mem_filter.1 ha).2
    · intro hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_powerset.1 hI' hb)
      exact ⟨a, Finset.mem_filter.2 ⟨ha, hb⟩, rfl⟩
  · have hIJ := Finset.mem_powerset.1 hI
    have h1 : (J.image F \ I.image F).card = (J \ I).card := by
      rw [Finset.card_sdiff_of_subset (Finset.image_subset_image hIJ), Finset.card_sdiff_of_subset hIJ,
        Finset.card_image_of_injOn (fun a ha b hb hab => hF a ha b hb hab),
        Finset.card_image_of_injOn (fun a ha b hb hab => hF a (hIJ ha) b (hIJ hb) hab)]
    refine congrArg₂ (· * ·) (congrArg (HPow.hPow (-1 : ℝ)) ?_) (h I hIJ).symm
    convert h1.symm

lemma exa_moeb_zero {A : Type*} {f : Finset A → ℝ} {J : Finset A} (h : ∀ I ⊆ J, f I = 0) : moeb f J = 0 :=
  Finset.sum_eq_zero fun I hI => by rw [h I (Finset.mem_powerset.1 hI), mul_zero]

/-! ### 2. The matrices of a pattern -/

namespace exa_Sim

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m m' : ℕ} [NeZero m] [NeZero m'] {S : exa_Sim 𝒟 m m'}
  {P : Finset (Seed m 𝒟.L)} {P' : Finset (Seed m' 𝒟.L)} (hP : S.AgP P P')

lemma exa_injOn {j : ℕ} {I : Finset (TorusSite (m * 𝒟.L))} (hI : ∀ x ∈ I, S.D j x) :
    ∀ a ∈ I, ∀ b ∈ I, S.F a = S.F b → a = b := fun a ha b hb hab =>
  S.injF (S.exa_mono (Nat.zero_le _) (hI a ha)) (S.exa_mono (Nat.zero_le _) (hI b hb)) hab

lemma exa_mem_img {j : ℕ} {I : Finset (TorusSite (m * 𝒟.L))} (hI : ∀ x ∈ I, S.D j x) {x : TorusSite (m * 𝒟.L)}
    (hx : S.D j x) : S.F x ∈ I.image S.F ↔ x ∈ I := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, hxy⟩
    rwa [← S.injF (S.exa_mono (Nat.zero_le _) (hI y hy)) (S.exa_mono (Nat.zero_le _) hx) hxy]
  · exact fun h => ⟨x, h, rfl⟩

include hP

lemma exa_extId {x y : TorusSite (m * 𝒟.L)} (hx : S.D 3 x) (hy : S.D 3 y) :
    𝒟.extId m' P' (S.F x) (S.F y) = 𝒟.extId m P x y := by
  unfold GasData.extId
  rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
  refine if_congr ⟨fun h => ?_, fun h => by rw [h]⟩ (if_congr (exa_hole_iff hP hx) rfl rfl) rfl
  exact S.injF (S.exa_mono (Nat.zero_le _) hx) (S.exa_mono (Nat.zero_le _) hy) h

lemma exa_quadMat {x y : TorusSite (m * 𝒟.L)} (hx : S.D 4 x) (hy : S.D 4 y) :
    𝒟.quadMat m' P' (S.F x) (S.F y) = 𝒟.quadMat m P x y := by
  unfold GasData.quadMat
  simp only [Matrix.of_apply]
  refine if_congr (or_congr (exa_hole_iff hP (S.exa_Dmono (by omega) hx))
    (exa_hole_iff hP (S.exa_Dmono (by omega) hy))) rfl ?_
  refine (exa_sum_tr (fun i => S.In 3 (exa_site 𝒟 m i)) S.row _ _ (fun a b ha hb hab =>
    exa_row_inj (S.exa_mono (Nat.zero_le _) ha) (S.exa_mono (Nat.zero_le _) hb) hab)
    (fun i hi => ?_) (fun i' hi' => ?_) (fun i hi => ?_)).symm
  · have h0 : 𝒟.rowMat m i x ≠ 0 := fun h0 => hi (by simp [h0])
    have h1 := exa_rowMat_supp S.sc h0
    rw [torusSiteDist_symm] at h1
    exact S.step hx h1
  · have h0 : 𝒟.rowMat m' i' (S.F x) ≠ 0 := fun h0 => hi' (by simp [h0])
    have h1 := exa_rowMat_supp S.sc h0
    rw [torusSiteDist_symm, S.exa_blk hx] at h1
    exact exa_row_surj hx h1
  · rw [exa_rowMat (S.exa_mono (Nat.zero_le _) hi) (S.exa_mono (Nat.zero_le _) hx),
      exa_rowMat (S.exa_mono (Nat.zero_le _) hi) (S.exa_mono (Nat.zero_le _) hy)]
    exact if_congr (exa_sel_iff hP hi).symm rfl rfl

lemma exa_errMat {x y : TorusSite (m * 𝒟.L)} (hx : S.D 4 x) (hy : S.D 5 y) :
    (𝒟.quadMat m' P' * 𝒟.winCov m' P' - 𝒟.extId m' P') (S.F x) (S.F y) =
      (𝒟.quadMat m P * 𝒟.winCov m P - 𝒟.extId m P) x y := by
  have hr : kernelRange 𝒟.R ≤ 40 * 𝒟.R := S.sc.kr.trans (by omega)
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
    exa_extId hP (S.exa_Dmono (by omega) hx) (S.exa_Dmono (by omega) hy)]
  congr 1
  refine (exa_sum_tr (fun z => S.D 4 z) S.F _ _ (fun a b ha hb hab =>
    S.injF (S.exa_mono (Nat.zero_le _) ha) (S.exa_mono (Nat.zero_le _) hb) hab)
    (fun z hz => ?_) (fun z' hz' => ?_) (fun z hz => ?_)).symm
  · have h1 := (exa_winCov_supp 𝒟 m (right_ne_zero_of_mul hz)).1
    rw [torusSiteDist_symm] at h1
    exact S.exa_stepD hy (h1.trans hr)
  · have h1 := (exa_winCov_supp 𝒟 m' (right_ne_zero_of_mul hz')).1
    rw [torusSiteDist_symm] at h1
    obtain ⟨z, hz, hz', -⟩ := S.exa_surjD hy (h1.trans hr)
    exact ⟨z, hz, hz'⟩
  · rw [exa_quadMat hP hx hz, exa_winCov hP hz (S.exa_Dmono (by omega) hy)]

omit hP in
lemma _root_.PCMMassGap.exa_resWin_eq {n : ℕ} [NeZero n] (P : Finset (Seed n 𝒟.L)) (u : ℝ)
    (y x : TorusSite (n * 𝒟.L)) :
    𝒟.resWin n P u y x = if x ∈ 𝒟.hole n P then 0 else
      exa_winEnt (fun a b => 𝒟.winCov n P a b + if a = b then u else 0) (exa_win 𝒟 n (𝒟.hole n P) (𝒟.R : ℝ) x)
        y x := by
  rw [← exa_extend_win]
  unfold GasData.resWin
  congr 2
  ext a b
  simp only [Matrix.of_apply, Subtype.ext_iff]

omit hP in
lemma _root_.PCMMassGap.exa_resWin_supp {n : ℕ} [NeZero n] {P : Finset (Seed n 𝒟.L)} {u : ℝ}
    {y x : TorusSite (n * 𝒟.L)} (h : 𝒟.resWin n P u y x ≠ 0) : torusSiteDist (n * 𝒟.L) x y ≤ 𝒟.R := by
  rw [exa_resWin_eq] at h
  by_cases hx : x ∈ 𝒟.hole n P
  · simp [hx] at h
  rw [ite_eq_right hx] at h
  have h2 := (Finset.mem_filter.1 (exa_winEnt_supp h).1).2.2
  rw [exa_L1] at h2
  exact_mod_cast h2

lemma exa_resWin (u : ℝ) {x y : TorusSite (m * 𝒟.L)} (hx : S.D 5 x) (hy : S.D 4 y) :
    𝒟.resWin m' P' u (S.F y) (S.F x) = 𝒟.resWin m P u y x := by
  rw [exa_resWin_eq, exa_resWin_eq]
  refine if_congr (exa_hole_iff hP (S.exa_Dmono (by omega) hx)) rfl ?_
  refine exa_winEnt_sim hP (by omega) hx hy (by omega) fun a b ha hb => ?_
  rw [exa_winCov hP ha hb]
  congr 1
  refine if_congr ⟨fun h => ?_, fun h => by rw [h]⟩ rfl rfl
  exact S.injF (S.exa_mono (Nat.zero_le _) ha) (S.exa_mono (Nat.zero_le _) hb) h

lemma exa_resErr (u : ℝ) {x y : TorusSite (m * 𝒟.L)} (hx : S.D 4 x) (hy : S.D 5 y) :
    ((𝒟.winCov m' P' + u • 𝒟.extId m' P') * 𝒟.resWin m' P' u - 𝒟.extId m' P') (S.F x) (S.F y) =
      ((𝒟.winCov m P + u • 𝒟.extId m P) * 𝒟.resWin m P u - 𝒟.extId m P) x y := by
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
    exa_extId hP (S.exa_Dmono (by omega) hx) (S.exa_Dmono (by omega) hy)]
  congr 1
  refine (exa_sum_tr (fun z => S.D 4 z) S.F _ _ (fun a b ha hb hab =>
    S.injF (S.exa_mono (Nat.zero_le _) ha) (S.exa_mono (Nat.zero_le _) hb) hab)
    (fun z hz => ?_) (fun z' hz' => ?_) (fun z hz => ?_)).symm
  · exact S.exa_stepD hy ((exa_resWin_supp (right_ne_zero_of_mul hz)).trans (by omega))
  · obtain ⟨z, hz, hz', -⟩ := S.exa_surjD hy ((exa_resWin_supp (right_ne_zero_of_mul hz')).trans (by omega))
    exact ⟨z, hz, hz'⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply]
    rw [exa_winCov hP hx hz, exa_extId hP (S.exa_Dmono (by omega) hx) (S.exa_Dmono (by omega) hz),
      exa_resWin hP u hy hz]

lemma exa_ratioMat {I : Finset (TorusSite (m * 𝒟.L))} (hI : ∀ x ∈ I, S.D 5 x) {x y : TorusSite (m * 𝒟.L)}
    (hx : S.D 5 x) (hy : S.D 5 y) :
    𝒟.ratioMat m' P' (I.image S.F) (S.F x) (S.F y) = 𝒟.ratioMat m P I x y := by
  unfold GasData.ratioMat
  exact exa_ratio_tr (exa_injOn hI)
    (fun a ha b hb => exa_errMat hP (S.exa_Dmono (by omega) (hI a ha)) (hI b hb))
    (fun a ha b hb => exa_quadMat hP (S.exa_Dmono (by omega) (hI a ha)) (S.exa_Dmono (by omega) (hI b hb)))
    (exa_mem_img hI hx) (exa_mem_img hI hy)

omit hP in
lemma _root_.PCMMassGap.exa_ratio_zero {n : ℕ} [NeZero n] (P : Finset (Seed n 𝒟.L))
    {I : Finset (TorusSite (n * 𝒟.L))} {x y : TorusSite (n * 𝒟.L)} (h : ¬(x ∈ I ∧ y ∈ I)) :
    𝒟.ratioMat n P I x y = 0 := by
  unfold GasData.ratioMat
  rw [exa_ratio_apply, dite_eq_right h]

/-- The quadratic letter. -/
lemma exa_quadAt {Z : GasData.Field M m 𝒟.L} {Z' : GasData.Field M m' 𝒟.L}
    (hZ : ∀ x, S.D 0 x → ∀ a, Z' (S.F x, a) = Z (x, a)) {J : Finset (TorusSite (m * 𝒟.L))}
    (hJ : ∀ x ∈ J, S.D 5 x) : 𝒟.quadAt m' P' Z' (J.image S.F) = 𝒟.quadAt m P Z J := by
  have hzero : ∀ {n : ℕ} [NeZero n] (P : Finset (Seed n 𝒟.L)) (J : Finset (TorusSite (n * 𝒟.L)))
      (x y : TorusSite (n * 𝒟.L)), ¬(x ∈ J ∧ y ∈ J) → moeb (fun I => 𝒟.ratioMat n P I x y) J = 0 :=
    fun P J x y h => exa_moeb_zero fun I hI => exa_ratio_zero P fun h' => h ⟨hI h'.1, hI h'.2⟩
  have hinj := exa_injOn hJ
  unfold GasData.quadAt
  congr 1
  refine (exa_sum_tr (fun x => x ∈ J) S.F _ _ (fun a b ha hb => hinj a ha b hb) (fun x hx => ?_) (fun x' hx' => ?_)
    (fun x hx => ?_)).symm
  · by_contra hn
    exact hx (Finset.sum_eq_zero fun y _ => by rw [hzero _ _ _ _ fun h => hn h.1, zero_mul])
  · by_contra hn
    refine hx' (Finset.sum_eq_zero fun y _ => ?_)
    rw [hzero _ _ _ _ fun h => hn ?_, zero_mul]
    obtain ⟨x, hx, hxx⟩ := Finset.mem_image.1 h.1
    exact ⟨x, hx, hxx⟩
  · refine exa_sum_tr (fun y => y ∈ J) S.F _ _ (fun a b ha hb => hinj a ha b hb) (fun y hy => ?_) (fun y' hy' => ?_)
      (fun y hy => ?_)
    · by_contra hn
      exact hy (by rw [hzero _ _ _ _ fun h => hn h.2, zero_mul])
    · by_contra hn
      refine hy' ?_
      rw [hzero _ _ _ _ fun h => hn ?_, zero_mul]
      obtain ⟨x, hx, hxx⟩ := Finset.mem_image.1 h.2
      exact ⟨x, hx, hxx⟩
    · have h1 : moeb (fun I => 𝒟.ratioMat m' P' I (S.F x) (S.F y)) (J.image S.F) =
          moeb (fun I => 𝒟.ratioMat m P I x y) J :=
        exa_moeb_tr hinj fun I hI => exa_ratioMat hP (fun z hz => hJ z (hI hz)) (hJ x hx) (hJ y hy)
      rw [h1]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by
        rw [hZ x (S.exa_mono (Nat.zero_le _) (hJ x hx)), hZ y (S.exa_mono (Nat.zero_le _) (hJ y hy))]

lemma exa_detRest {I : Finset (TorusSite (m * 𝒟.L))} (hI : ∀ x ∈ I, S.D 5 x) :
    𝒟.detRest m' P' (I.image S.F) = 𝒟.detRest m P I := by
  unfold GasData.detRest
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  exact exa_trace_tr (exa_injOn hI)
    (fun a ha b hb => exa_resErr hP u (S.exa_Dmono (by omega) (hI a ha)) (hI b hb))
    (fun a ha b hb => exa_resWin hP u (hI b hb) (S.exa_Dmono (by omega) (hI a ha)))

omit hP in
lemma exa_agP_empty : S.AgP ∅ ∅ := fun s₀ z _ _ => by simp

/-- The determinant letter. -/
lemma exa_detAt {J : Finset (TorusSite (m * 𝒟.L))} (hJ : ∀ x ∈ J, S.D 5 x) :
    𝒟.detAt m' P' (J.image S.F) = 𝒟.detAt m P J := by
  unfold GasData.detAt
  rw [exa_moeb_tr (exa_injOn hJ) fun I hI => exa_detRest hP fun z hz => hJ z (hI hz),
    exa_moeb_tr (exa_injOn hJ) fun I hI => exa_detRest exa_agP_empty fun z hz => hJ z (hI hz)]

/-- The leading term of the determinant. -/
lemma exa_detLead {x : TorusSite (m * 𝒟.L)} (hx : S.D 5 x) : 𝒟.detLead m' P' (S.F x) = 𝒟.detLead m P x := by
  unfold GasData.detLead
  refine if_congr (exa_hole_iff hP (S.exa_Dmono (by omega) hx)) rfl ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only
  rw [exa_resWin hP u hx (S.exa_Dmono (by omega) hx)]

end exa_Sim

end PCMMassGap
