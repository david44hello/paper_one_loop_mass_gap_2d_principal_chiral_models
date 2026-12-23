-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactStack30B
import Mathlib

/-!
# Section 3, the gas of one step: transport of a pattern, its covariance and its spins

Seeds, holes, the window covariance, the predicted angles and the fine spins of a pattern, read along a local
similarity.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

lemma exa_L1 {n : ℕ} (x y : TorusSite n) : torusL1Dist n x y = (torusSiteDist n x y : ℝ) := by
  unfold torusL1Dist torusSiteDist; push_cast; rfl

/-! ### 1. Window inverses -/

/-- Inverse matrices under a renaming of the indices, for any instances. -/
lemma exa_inv_equiv {A A' : Type*} {_ : Fintype A} {_ : Fintype A'} {_ : DecidableEq A} {_ : DecidableEq A'}
    (e : A ≃ A') (N' : Matrix A A ℝ) (N : Matrix A' A' ℝ) (h : ∀ a b, N' a b = N (e a) (e b)) (a b : A) :
    N'⁻¹ a b = N⁻¹ (e a) (e b) := by
  have h1 : N' = N.submatrix e e := by ext a b; exact h a b
  rw [h1, Matrix.inv_submatrix_equiv]
  rfl

/-- Entry of the inverse of the principal submatrix on `W`, zero off `W`. -/
noncomputable def exa_winEnt {A : Type*} (B : A → A → ℝ) (W : Finset A) (y x : A) : ℝ :=
  if h : y ∈ W ∧ x ∈ W then (Matrix.of fun a b : {z // z ∈ W} => B a.1 b.1)⁻¹ ⟨y, h.1⟩ ⟨x, h.2⟩ else 0

lemma exa_winEnt_tr {A A' : Type*} [DecidableEq A'] (F : A → A') (U : A → Prop) (hF : ∀ a b, U a → U b → F a = F b → a = b)
    (B : A → A → ℝ) (B' : A' → A' → ℝ) (W : Finset A) (hW : ∀ a ∈ W, U a)
    (hB : ∀ a ∈ W, ∀ b ∈ W, B' (F a) (F b) = B a b) {y x : A} (hy : U y) (hx : U x) :
    exa_winEnt B' (W.image F) (F y) (F x) = exa_winEnt B W y x := by
  have hmem : ∀ z, U z → (F z ∈ W.image F ↔ z ∈ W) := fun z hz => by
    constructor
    · intro h
      obtain ⟨w, hw, hwz⟩ := Finset.mem_image.1 h
      rwa [← hF w z (hW w hw) hz hwz]
    · exact Finset.mem_image_of_mem F
  unfold exa_winEnt
  by_cases h : y ∈ W ∧ x ∈ W
  · have h' : F y ∈ W.image F ∧ F x ∈ W.image F := ⟨(hmem y hy).2 h.1, (hmem x hx).2 h.2⟩
    rw [dite_eq_left h, dite_eq_left h']
    let e : {z // z ∈ W} ≃ {z // z ∈ W.image F} := Equiv.ofBijective
      (fun a => ⟨F a.1, Finset.mem_image_of_mem F a.2⟩)
      ⟨fun a b hab => Subtype.ext (hF _ _ (hW _ a.2) (hW _ b.2) (congrArg Subtype.val hab)), fun b => by
        obtain ⟨w, hw, hwb⟩ := Finset.mem_image.1 b.2
        exact ⟨⟨w, hw⟩, Subtype.ext hwb⟩⟩
    exact (exa_inv_equiv e (Matrix.of fun a b : {z // z ∈ W} => B a.1 b.1)
      (Matrix.of fun a b : {z // z ∈ W.image F} => B' a.1 b.1)
      (fun a b => (hB a.1 a.2 b.1 b.2).symm) ⟨y, h.1⟩ ⟨x, h.2⟩).symm
  · have h' : ¬(F y ∈ W.image F ∧ F x ∈ W.image F) := fun h' => h ⟨(hmem y hy).1 h'.1, (hmem x hx).1 h'.2⟩
    rw [dite_eq_right h, dite_eq_right h']

/-- Window inverses on a subtype, in terms of the ambient type. -/
lemma exa_pwin {A : Type*} (p : A → Prop) [Fintype {z // p z}] [DecidableEq {z // p z}] (B : A → A → ℝ)
    (Win : {z // p z} → Finset {z // p z}) (W : Finset A) (y x : {z // p z})
    (hm : ∀ z, z ∈ Win x ↔ z.1 ∈ W) (hW : ∀ a ∈ W, p a) :
    principalWindowInvMat (fun a b => B a.1 b.1) Win y x = exa_winEnt B W y.1 x.1 := by
  unfold principalWindowInvMat exa_winEnt
  by_cases h1 : y.1 ∈ W
  · by_cases h2 : x.1 ∈ W
    · rw [dite_eq_left ((hm y).2 h1), dite_eq_left ((hm x).2 h2), dite_eq_left ⟨h1, h2⟩]
      let e : {z // z ∈ Win x} ≃ {z // z ∈ W} :=
        { toFun := fun a => ⟨a.1.1, (hm a.1).1 a.2⟩
          invFun := fun a => ⟨⟨a.1, hW _ a.2⟩, (hm _).2 a.2⟩
          left_inv := fun a => rfl
          right_inv := fun a => rfl }
      exact exa_inv_equiv e (Matrix.of fun a b : {z // z ∈ Win x} => B a.1.1 b.1.1)
        (Matrix.of fun a b : {z // z ∈ W} => B a.1 b.1) (fun a b => rfl) ⟨y, (hm y).2 h1⟩ ⟨x, (hm x).2 h2⟩
    · rw [dite_eq_left ((hm y).2 h1), dite_eq_right (fun h => h2 ((hm x).1 h)), dite_eq_right (fun h => h2 h.2)]
  · rw [dite_eq_right (fun h => h1 ((hm y).1 h)), dite_eq_right (fun h => h1 h.1)]

section Ext

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (n : ℕ) [NeZero n]

/-- Exterior sites within distance `r` of `x`. -/
noncomputable def exa_win (Hole : Finset (TorusSite (n * 𝒟.L))) (r : ℝ) (x : TorusSite (n * 𝒟.L)) :
    Finset (TorusSite (n * 𝒟.L)) := Finset.univ.filter fun z => z ∉ Hole ∧ torusL1Dist (n * 𝒟.L) x z ≤ r

lemma exa_ext_mem {Hole : Finset (TorusSite (n * 𝒟.L))} {z : TorusSite (n * 𝒟.L)} :
    z ∈ holeExteriorSites n 𝒟.L Hole ↔ z ∉ Hole := by simp [holeExteriorSites]

lemma exa_extend_win (B : TorusSite (n * 𝒟.L) → TorusSite (n * 𝒟.L) → ℝ) (Hole : Finset (TorusSite (n * 𝒟.L)))
    (r : ℝ) (y x : TorusSite (n * 𝒟.L)) :
    𝒟.extend n Hole (principalWindowInvMat (fun a b => B a.1 b.1) (holeExtWindow n 𝒟.L Hole r)) y x =
      if x ∈ Hole then 0 else exa_winEnt B (exa_win 𝒟 n Hole r x) y x := by
  unfold GasData.extend
  simp only [Matrix.of_apply]
  by_cases hx : x ∈ Hole
  · have hx' : x ∉ holeExteriorSites n 𝒟.L Hole := fun h => (exa_ext_mem 𝒟 n).1 h hx
    simp [hx, hx']
  have hx' : x ∈ holeExteriorSites n 𝒟.L Hole := (exa_ext_mem 𝒟 n).2 hx
  rw [ite_eq_right hx]
  by_cases hy : y ∈ Hole
  · have hy' : y ∉ holeExteriorSites n 𝒟.L Hole := fun h => (exa_ext_mem 𝒟 n).1 h hy
    have : ¬(y ∈ exa_win 𝒟 n Hole r x ∧ x ∈ exa_win 𝒟 n Hole r x) := fun h =>
      (Finset.mem_filter.1 h.1).2.1 hy
    simp [hy', exa_winEnt, this]
  have hy' : y ∈ holeExteriorSites n 𝒟.L Hole := (exa_ext_mem 𝒟 n).2 hy
  rw [dite_eq_left hy', dite_eq_left hx']
  refine exa_pwin (fun z => z ∈ holeExteriorSites n 𝒟.L Hole) B _ _ ⟨y, hy'⟩ ⟨x, hx'⟩ (fun z => ?_)
    (fun a ha => (exa_ext_mem 𝒟 n).2 (Finset.mem_filter.1 ha).2.1)
  simp only [holeExtWindow, exa_win, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨(exa_ext_mem 𝒟 n).1 z.2, h⟩, fun h => h.2⟩

lemma exa_winCov_eq (Pt : Finset (Seed n 𝒟.L)) (x y : TorusSite (n * 𝒟.L)) :
    𝒟.winCov n Pt x y = 1 / 2 * (
      (if y ∈ 𝒟.hole n Pt then 0 else
        exa_winEnt (𝒟.prec n) (exa_win 𝒟 n (𝒟.hole n Pt) (kernelRange 𝒟.R) y) x y) +
      if x ∈ 𝒟.hole n Pt then 0 else
        exa_winEnt (𝒟.prec n) (exa_win 𝒟 n (𝒟.hole n Pt) (kernelRange 𝒟.R) x) y x) := by
  rw [← exa_extend_win, ← exa_extend_win]
  unfold GasData.winCov GasData.extend
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  by_cases hx : x ∈ holeExteriorSites n 𝒟.L (𝒟.hole n Pt) <;>
    by_cases hy : y ∈ holeExteriorSites n 𝒟.L (𝒟.hole n Pt) <;> simp [hx, hy]

lemma exa_winEnt_supp {A : Type*} {B : A → A → ℝ} {W : Finset A} {y x : A} (h : exa_winEnt B W y x ≠ 0) :
    y ∈ W ∧ x ∈ W := by
  by_contra hn
  exact h (by unfold exa_winEnt; rw [dite_eq_right hn])

lemma exa_winCov_supp {Pt : Finset (Seed n 𝒟.L)} {x y : TorusSite (n * 𝒟.L)} (h : 𝒟.winCov n Pt x y ≠ 0) :
    torusSiteDist (n * 𝒟.L) x y ≤ kernelRange 𝒟.R ∧ x ∉ 𝒟.hole n Pt ∧ y ∉ 𝒟.hole n Pt := by
  rw [exa_winCov_eq] at h
  have h1 : ∀ x y : TorusSite (n * 𝒟.L),
      (if y ∈ 𝒟.hole n Pt then 0 else
        exa_winEnt (𝒟.prec n) (exa_win 𝒟 n (𝒟.hole n Pt) (kernelRange 𝒟.R) y) x y) ≠ 0 →
      torusSiteDist (n * 𝒟.L) x y ≤ kernelRange 𝒟.R ∧ x ∉ 𝒟.hole n Pt ∧ y ∉ 𝒟.hole n Pt := by
    intro x y h
    by_cases hy : y ∈ 𝒟.hole n Pt
    · simp [hy] at h
    rw [ite_eq_right hy] at h
    have h2 := (Finset.mem_filter.1 (exa_winEnt_supp h).1).2
    rw [exa_L1, torusSiteDist_symm] at h2
    exact ⟨by exact_mod_cast h2.2, h2.1, hy⟩
  rcases ne_or_eq (if y ∈ 𝒟.hole n Pt then 0 else
        exa_winEnt (𝒟.prec n) (exa_win 𝒟 n (𝒟.hole n Pt) (kernelRange 𝒟.R) y) x y) 0 with h2 | h2
  · exact h1 x y h2
  · rw [h2, zero_add] at h
    have h3 := h1 y x (right_ne_zero_of_mul h)
    rw [torusSiteDist_symm]
    exact ⟨h3.1, h3.2.2, h3.2.1⟩

/-! ### 2. Rows as linear forms -/

/-- Block at which a row sits. -/
noncomputable def exa_site (i : GasData.Row n 𝒟.L) : TorusSite n :=
  match i with
  | .inl f => blockOfFine n 𝒟.L (fineTurn n 𝒟.L f.1 f.2.2)
  | .inr o => coarseTurn n o.1 o.2

lemma exa_rowMat_inl (f : FineRow n 𝒟.L) (y : TorusSite (n * 𝒟.L)) :
    𝒟.rowMat n (.inl f) (fineTurn n 𝒟.L f.1 y) = StepModel.rowWeight * 𝒟.model.kerX n f.2 y := by
  unfold GasData.rowMat
  simp only
  congr 1
  rw [Finset.sum_eq_single y]
  · simp
  · intro z _ hz
    have h0 : fineTurn n 𝒟.L f.1 z ≠ fineTurn n 𝒟.L f.1 y :=
      fun h => hz ((vac_turn ((𝒟.L - 1 : ℕ) : ZMod (n * 𝒟.L)) f.1).injective h)
    rw [ite_eq_right h0]
  · simp

lemma exa_linRow_eq (ξ : TorusSite (n * 𝒟.L) → Fin M.dim → ℝ) (i : GasData.Row n 𝒟.L) (a : Fin M.dim) :
    𝒟.linRow n ξ i a = ∑ x, 𝒟.rowMat n i x * ξ x a := by
  rcases i with f | o
  · rw [← (vac_turn ((𝒟.L - 1 : ℕ) : ZMod (n * 𝒟.L)) f.1).sum_comp]
    unfold GasData.linRow StepModel.linF
    simp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) (exa_rowMat_inl 𝒟 n f y).symm)
  · unfold GasData.linRow StepModel.linO GasData.rowMat
    simp only
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring

variable {𝒟 n}

lemma exa_rowMat_supp (h𝒟 : exa_Scales 𝒟) {i : GasData.Row n 𝒟.L} {x : TorusSite (n * 𝒟.L)}
    (h : 𝒟.rowMat n i x ≠ 0) : torusSiteDist n (exa_site 𝒟 n i) (blockOfFine n 𝒟.L x) ≤ exa_e 𝒟 := by
  rcases i with f | o
  · obtain ⟨y, rfl⟩ := (vac_turn ((𝒟.L - 1 : ℕ) : ZMod (n * 𝒟.L)) f.1).surjective x
    have h1 := exa_rowMat_inl 𝒟 n f y
    rw [show vac_turn ((𝒟.L - 1 : ℕ) : ZMod (n * 𝒟.L)) f.1 y = fineTurn n 𝒟.L f.1 y from rfl, h1] at h
    have h2 := exa_kerX_supp (i := f.2.1) (y₀ := f.2.2) (right_ne_zero_of_mul h)
    refine h𝒟.fine ?_
    rw [show vac_turn ((𝒟.L - 1 : ℕ) : ZMod (n * 𝒟.L)) f.1 y = fineTurn n 𝒟.L f.1 y from rfl,
      exa_Sim.exa_dist_turnF]
    exact h2.trans ((h𝒟.kr).trans (by omega))
  · have h1 : torusQ smoothL5Profile1D 𝒟.L n (coarseTurn n o.1 o.2) x ≠ 0 := by
      intro h0
      apply h
      simp [GasData.rowMat, h0]
    rw [exa_torusQ_supp h𝒟.L_ge h1]
    simp [exa_site, torusSiteDist_self]

end Ext

end PCMMassGap
