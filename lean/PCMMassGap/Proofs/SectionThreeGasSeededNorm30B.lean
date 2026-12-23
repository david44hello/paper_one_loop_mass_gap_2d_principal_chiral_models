-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededGeom30B
public import PCMMassGap.Proofs.SectionThreeGasSeededTests30B
public import PCMMassGap.Proofs.SectionThreeGasSeededNormCard30B
public import PCMMassGap.Proofs.SectionThreeGasSeededCovar30B
public import PCMMassGap.Proofs.SectionThreeGasSectorDet30B
public import PCMMassGap.Proofs.SectionThreeGasExactCore30B
import Mathlib

/-!
# Section 3, families with seeds: normalization of the frozen sites

`v1.tex` lines 1036-1042, `[SharpO4, (5.20)]`. The leading term of `log det C` at a site lies between `log (1 / ell)` and
`log ell`, since the diagonal of a window inverse of `C + u` lies between `(ell + u)⁻¹` and `(ell⁻¹ + u)⁻¹`. It changes
only within `16 R` of the pattern. So each seed costs a power of `ell`, which is much less than `p`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical

/-! ### 1. Diagonal of a resolvent -/

section Diag

variable {A : Type*} [Fintype A] [DecidableEq A] {C : Matrix A A ℝ} {a b : ℝ}

/-- A symmetric matrix with a positive lower bound is positive definite. -/
lemma seec_posDef (hC : C.IsSymm) (ha : 0 < a) (hlo : ∀ w : A → ℝ, a * ∑ x, w x ^ 2 ≤ w ⬝ᵥ (C *ᵥ w)) : C.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun w hw => ?_
  · ext x y
    simpa using hC.apply x y
  · obtain ⟨x, hx⟩ := Function.ne_iff.mp hw
    have h1 : 0 < ∑ x, w x ^ 2 :=
      Finset.sum_pos' (fun y _ => sq_nonneg _) ⟨x, Finset.mem_univ x, by have : w x ≠ 0 := hx; positivity⟩
    have h2 := hlo w
    have h3 : star w = w := by ext; simp
    rw [h3]
    exact lt_of_lt_of_le (by positivity) h2

/-- The diagonal of the resolvent lies between the values at the spectral bounds. -/
theorem seec_diag_bounds (hC : C.IsSymm) (ha : 0 < a) (hlo : ∀ w : A → ℝ, a * ∑ x, w x ^ 2 ≤ w ⬝ᵥ (C *ᵥ w))
    (hhi : ∀ w : A → ℝ, w ⬝ᵥ (C *ᵥ w) ≤ b * ∑ x, w x ^ 2) (x : A) {u : ℝ} (hu : 0 ≤ u) :
    (b + u)⁻¹ ≤ (C + u • (1 : Matrix A A ℝ))⁻¹ x x ∧ (C + u • (1 : Matrix A A ℝ))⁻¹ x x ≤ (a + u)⁻¹ := by
  set N := C + u • (1 : Matrix A A ℝ) with hN
  have hquad : ∀ w : A → ℝ, w ⬝ᵥ (N *ᵥ w) = w ⬝ᵥ (C *ᵥ w) + u * ∑ x, w x ^ 2 := fun w => by
    rw [hN, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    congr 2
    exact Finset.sum_congr rfl fun y _ => by ring
  have hNs : N.IsSymm := by
    rw [hN]; exact hC.add (Matrix.isSymm_one.smul u)
  have hNlo : ∀ w : A → ℝ, (a + u) * ∑ x, w x ^ 2 ≤ w ⬝ᵥ (N *ᵥ w) := fun w => by
    rw [hquad, add_mul]; linarith [hlo w]
  have hau : 0 < a + u := by linarith
  have hdet : IsUnit N.det := (seec_posDef hNs hau hNlo).det_pos.ne'.isUnit
  set w : A → ℝ := fun y => N⁻¹ y x with hw
  have hNw : N *ᵥ w = Pi.single x 1 := by
    have h1 : N * N⁻¹ = 1 := Matrix.mul_nonsing_inv N hdet
    ext y
    have h2 := congrFun (congrFun h1 y) x
    rw [Matrix.mul_apply, Matrix.one_apply] at h2
    rw [Pi.single_apply]
    exact h2
  have hQ : w ⬝ᵥ (N *ᵥ w) = w x := by rw [hNw]; simp
  have hx1 : w x ^ 2 ≤ ∑ y, w y ^ 2 :=
    Finset.single_le_sum (f := fun y => w y ^ 2) (fun y _ => sq_nonneg _) (Finset.mem_univ x)
  have h1 : (a + u) * w x ^ 2 ≤ w x := by
    have h2 := hNlo w
    rw [hQ] at h2
    exact (mul_le_mul_of_nonneg_left hx1 hau.le).trans h2
  have hsingle : ∑ y, (Pi.single x (1 : ℝ) : A → ℝ) y ^ 2 = 1 := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [hy]
    · simp
  have hNx : N x x ≤ b + u := by
    have h2 := hhi (Pi.single x 1)
    have h3 := hquad (Pi.single x 1)
    rw [hsingle] at h2 h3
    have h4 : (Pi.single x (1 : ℝ) : A → ℝ) ⬝ᵥ (N *ᵥ Pi.single x 1) = N x x := by simp
    rw [h4] at h3
    linarith
  have hNx0 : a + u ≤ N x x := by
    have h2 := hNlo (Pi.single x 1)
    rw [hsingle] at h2
    have h4 : (Pi.single x (1 : ℝ) : A → ℝ) ⬝ᵥ (N *ᵥ Pi.single x 1) = N x x := by simp
    rw [h4] at h2
    linarith
  have hbu : 0 < b + u := by linarith
  constructor
  · set s := (b + u)⁻¹ with hs
    have hs0 : 0 < s := inv_pos.mpr hbu
    have hsb : s * (b + u) = 1 := inv_mul_cancel₀ hbu.ne'
    have hcross : w ⬝ᵥ (N *ᵥ Pi.single x 1) = 1 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hNs.eq, hNw]; simp
    have h2 := hNlo (w - s • Pi.single x 1)
    have h3 : 0 ≤ (w - s • Pi.single x 1) ⬝ᵥ (N *ᵥ (w - s • Pi.single x 1)) :=
      (mul_nonneg hau.le (Finset.sum_nonneg fun y _ => sq_nonneg _)).trans h2
    have h4 : (w - s • Pi.single x 1) ⬝ᵥ (N *ᵥ (w - s • Pi.single x 1)) = w x - 2 * s + s ^ 2 * N x x := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_smul,
        smul_dotProduct, smul_dotProduct, dotProduct_smul, hQ, hcross, hNw]
      simp only [smul_eq_mul, single_dotProduct, Pi.single_eq_same, Matrix.mulVec_single_one, Matrix.col_apply]
      ring
    rw [h4] at h3
    change s ≤ w x
    nlinarith [mul_le_mul_of_nonneg_left hNx (sq_nonneg s)]
  · change w x ≤ (a + u)⁻¹
    rcases le_or_gt (w x) 0 with h2 | h2
    · exact h2.trans (inv_pos.mpr hau).le
    · rw [← one_div, le_div_iff₀ hau]
      refine le_of_mul_le_mul_right ?_ h2
      nlinarith

/-- The integral that gives the leading determinant lies between the logarithms of the spectral bounds. -/
theorem seec_diag_log (hC : C.IsSymm) (ha : 0 < a) (hb : 0 < b)
    (hlo : ∀ w : A → ℝ, a * ∑ x, w x ^ 2 ≤ w ⬝ᵥ (C *ᵥ w))
    (hhi : ∀ w : A → ℝ, w ⬝ᵥ (C *ᵥ w) ≤ b * ∑ x, w x ^ 2) (x : A) :
    Real.log a ≤ ∫ u in Set.Ioi (0 : ℝ), ((1 + u)⁻¹ - (C + u • (1 : Matrix A A ℝ))⁻¹ x x) ∧
      ∫ u in Set.Ioi (0 : ℝ), ((1 + u)⁻¹ - (C + u • (1 : Matrix A A ℝ))⁻¹ x x) ≤ Real.log b := by
  have hint := secw_diag_int C (seec_posDef hC ha hlo) x
  have key : ∀ u ∈ Set.Ioi (0 : ℝ), _ := fun u hu => seec_diag_bounds hC ha hlo hhi x (le_of_lt hu)
  constructor
  · rw [← secw_scalar_eq ha]
    exact setIntegral_mono_on (secw_scalar_int ha) hint measurableSet_Ioi fun u hu =>
      sub_le_sub_left (key u hu).2 _
  · rw [← secw_scalar_eq hb]
    exact setIntegral_mono_on hint (secw_scalar_int hb) measurableSet_Ioi fun u hu =>
      sub_le_sub_left (key u hu).1 _

end Diag

/-- Extension by zero of a vector on `W`. -/
noncomputable def seecExt {A : Type*} (W : Finset A) (w : {z // z ∈ W} → ℝ) (z : A) : ℝ :=
  if h : z ∈ W then w ⟨z, h⟩ else 0

lemma seec_ext_in {A : Type*} {W : Finset A} (w : {z // z ∈ W} → ℝ) (a : {z // z ∈ W}) : seecExt W w a.1 = w a := by
  unfold seecExt; rw [dite_eq_left a.2]

lemma seec_ext_out {A : Type*} {W : Finset A} (w : {z // z ∈ W} → ℝ) {z : A} (hz : z ∉ W) : seecExt W w z = 0 := by
  unfold seecExt; rw [dite_eq_right hz]

/-- The quadratic form of a principal submatrix is the form of the matrix on vectors that vanish outside. -/
lemma seec_sub_quad {A : Type*} [Fintype A] (W : Finset A) (C : Matrix A A ℝ) (w : {z // z ∈ W} → ℝ) :
    seecExt W w ⬝ᵥ (C *ᵥ seecExt W w) = w ⬝ᵥ ((Matrix.of fun a b : {z // z ∈ W} => C a.1 b.1) *ᵥ w) := by
  have hs : ∀ f : A → ℝ, (∀ z, z ∉ W → f z = 0) → ∑ z, f z = ∑ a : {z // z ∈ W}, f a.1 := fun f hf => by
    rw [Finset.sum_coe_sort W f, ← Finset.sum_subset (Finset.subset_univ _)]
    exact fun z _ hz => hf z hz
  simp only [dotProduct, Matrix.mulVec]
  rw [hs _ fun z hz => by rw [seec_ext_out w hz, zero_mul]]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hs _ fun z hz => by rw [seec_ext_out w hz, mul_zero]]
  simp only [seec_ext_in, Matrix.of_apply]

/-- The squares of a vector that vanishes outside `W`. -/
lemma seec_sub_sq {A : Type*} [Fintype A] {W S : Finset A} (hS : W ⊆ S) (w : {z // z ∈ W} → ℝ) :
    ∑ z ∈ S, seecExt W w z ^ 2 = ∑ a, w a ^ 2 := by
  rw [← Finset.sum_subset hS fun z _ hz => by rw [seec_ext_out w hz]; norm_num, ← Finset.sum_coe_sort W]
  simp only [seec_ext_in]

/-- The diagonal of the inverse on a window as a diagonal entry of a resolvent. -/
lemma seec_winEnt_diag {A : Type*} [Fintype A] {i₁ : ∀ a b : A, Decidable (a = b)} (B : Matrix A A ℝ) (W : Finset A)
    {i₂ : DecidableEq {z // z ∈ W}} {x : A} (hx : x ∈ W) (u : ℝ) :
    exa_winEnt (fun a b => B a b + if a = b then u else 0) W x x =
      ((Matrix.of fun a b : {z // z ∈ W} => B a.1 b.1) + u • (1 : Matrix {z // z ∈ W} {z // z ∈ W} ℝ))⁻¹
        ⟨x, hx⟩ ⟨x, hx⟩ := by
  have h : (Matrix.of fun a b : {z // z ∈ W} => B a.1 b.1 + if a.1 = b.1 then u else 0) =
      (Matrix.of fun a b : {z // z ∈ W} => B a.1 b.1) + u • (1 : Matrix {z // z ∈ W} {z // z ∈ W} ℝ) := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
      simp [hab, hab']
  unfold exa_winEnt
  rw [dite_eq_left ⟨hx, hx⟩, h]
  congr!

/-! ### 2. The leading determinant -/

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

/-- The leading determinant at a site is at most `log ell`. -/
theorem seec_lead_bound (hell : 1 ≤ 𝒟.ell) (Pt : Finset (Seed m 𝒟.L)) (hs : (𝒟.winCov m Pt).IsSymm)
    (hq : ∀ w : TorusSite (m * 𝒟.L) → ℝ, 𝒟.ell⁻¹ * ∑ x ∈ Finset.univ \ 𝒟.hole m Pt, w x ^ 2 ≤
        w ⬝ᵥ (𝒟.winCov m Pt *ᵥ w) ∧ w ⬝ᵥ (𝒟.winCov m Pt *ᵥ w) ≤ 𝒟.ell * ∑ x, w x ^ 2)
    (x : TorusSite (m * 𝒟.L)) : |𝒟.detLead m Pt x| ≤ Real.log 𝒟.ell := by
  have h0 : 0 < 𝒟.ell := by linarith
  unfold detLead
  split_ifs with hx
  · rw [abs_zero]; exact Real.log_nonneg hell
  set W := exa_win 𝒟 m (𝒟.hole m Pt) (𝒟.R : ℝ) x with hW
  have hxW : x ∈ W := Finset.mem_filter.2 ⟨Finset.mem_univ _, hx, by
    rw [torusL1Dist_self]; exact Nat.cast_nonneg _⟩
  have hWs : W ⊆ Finset.univ \ 𝒟.hole m Pt := fun z hz =>
    Finset.mem_sdiff.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hz).2.1⟩
  let C : Matrix {z // z ∈ W} {z // z ∈ W} ℝ := Matrix.of fun a b => 𝒟.winCov m Pt a.1 b.1
  have hC : C.IsSymm := by
    ext a b
    exact hs.apply a.1 b.1
  have key : ∀ u : ℝ, 𝒟.resWin m Pt u x x =
      (C + u • (1 : Matrix {z // z ∈ W} {z // z ∈ W} ℝ))⁻¹ ⟨x, hxW⟩ ⟨x, hxW⟩ := fun u => by
    rw [exa_resWin_eq, ite_eq_right hx]
    exact seec_winEnt_diag (𝒟.winCov m Pt) W hxW u
  simp only [key]
  obtain ⟨h1, h2⟩ := seec_diag_log hC (inv_pos.mpr h0) h0
    (fun w => by
      have h3 := (hq (seecExt W w)).1
      rwa [seec_sub_sq hWs, seec_sub_quad W] at h3)
    (fun w => by
      have h3 := (hq (seecExt W w)).2
      rwa [seec_sub_sq (Finset.subset_univ W), seec_sub_quad W] at h3) ⟨x, hxW⟩
  rw [Real.log_inv] at h1
  exact abs_le.mpr ⟨h1, h2⟩

/-- Farther than `16 R` from the pattern the leading determinant is that of the empty pattern. -/
theorem seec_lead_far {P : Finset (Seed m 𝒟.L)} {x : TorusSite (m * 𝒟.L)}
    (hx : ¬𝒟.near m P 16 {x}) : 𝒟.detLead m P x = 𝒟.detLead m ∅ x := by
  have hr : kernelRange 𝒟.R ≤ 𝒟.R := Nat.div_le_self _ _
  have hno : ∀ z, torusSiteDist (m * 𝒟.L) x z ≤ 13 * 𝒟.R → z ∉ 𝒟.hole m P := by
    intro z hz hzh
    obtain ⟨s, hs, y, hy, w, hw, hd⟩ := (Finset.mem_filter.1 hzh).2
    rw [Finset.mem_singleton.1 hy] at hd
    refine hx ⟨s, hs, x, Finset.mem_singleton_self _, w, hw, ?_⟩
    rw [exa_L1] at hd ⊢
    have h1 : torusSiteDist (m * 𝒟.L) z w ≤ 3 * 𝒟.R := by exact_mod_cast hd
    have h2 := torusSiteDist_triangle _ x z w
    exact_mod_cast (show torusSiteDist (m * 𝒟.L) x w ≤ 16 * 𝒟.R by omega)
  have hhole : ∀ z, z ∉ 𝒟.hole m ∅ := fun z hz => by
    obtain ⟨s, hs, -⟩ := (Finset.mem_filter.1 hz).2
    exact Finset.notMem_empty s hs
  have hwin : ∀ (y : TorusSite (m * 𝒟.L)) (r : ℕ), torusSiteDist (m * 𝒟.L) x y + r ≤ 13 * 𝒟.R →
      exa_win 𝒟 m (𝒟.hole m P) r y = exa_win 𝒟 m (𝒟.hole m ∅) r y := by
    intro y r hy
    refine Finset.filter_congr fun z _ => ?_
    refine and_congr_left fun hz => ?_
    rw [exa_L1, Nat.cast_le] at hz
    have h2 := torusSiteDist_triangle _ x y z
    exact iff_of_true (hno z (by omega)) (hhole z)
  have hcov : ∀ a b, torusSiteDist (m * 𝒟.L) x a ≤ 𝒟.R → torusSiteDist (m * 𝒟.L) x b ≤ 𝒟.R →
      𝒟.winCov m P a b = 𝒟.winCov m ∅ a b := by
    intro a b ha hb
    rw [exa_winCov_eq, exa_winCov_eq, hwin a _ (by omega), hwin b _ (by omega)]
    simp only [hno a (by omega), hno b (by omega), hhole]
  unfold GasData.detLead
  rw [ite_eq_right (hno x (by rw [torusSiteDist_self]; omega)), ite_eq_right (hhole x)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only
  congr 1
  rw [exa_resWin_eq, exa_resWin_eq, ite_eq_right (hno x (by rw [torusSiteDist_self]; omega)),
    ite_eq_right (hhole x), hwin x _ (by rw [torusSiteDist_self]; omega)]
  refine exa_winEnt_congr (fun a ha b hb => ?_) _ _
  have h1 := (Finset.mem_filter.1 ha).2.2
  have h2 := (Finset.mem_filter.1 hb).2.2
  rw [exa_L1, Nat.cast_le] at h1 h2
  rw [hcov a b h1 h2]

/-- The leading change of the determinant costs at most `2 ell ^ 6` for each seed. -/
theorem seec_lead_sum {K : O4Consts} (h : SeeReg K 𝒟)
    (hcov : ∀ Pt : Finset (Seed m 𝒟.L), (𝒟.winCov m Pt).IsSymm ∧
      ∀ w : TorusSite (m * 𝒟.L) → ℝ, 𝒟.ell⁻¹ * ∑ x ∈ Finset.univ \ 𝒟.hole m Pt, w x ^ 2 ≤
        w ⬝ᵥ (𝒟.winCov m Pt *ᵥ w) ∧ w ⬝ᵥ (𝒟.winCov m Pt *ᵥ w) ≤ 𝒟.ell * ∑ x, w x ^ 2)
    (Pt : Finset (Seed m 𝒟.L)) :
    ∑ x, (𝒟.detLead m Pt x - 𝒟.detLead m ∅ x) ≤ 2 * 𝒟.ell ^ 6 * Pt.card := by
  have hl := h.ell_big
  have h0 : 0 < 𝒟.ell := by linarith
  have hlog : Real.log 𝒟.ell ≤ 𝒟.ell := (Real.log_le_sub_one_of_pos h0).trans (by linarith)
  have hb : ∀ (P : Finset (Seed m 𝒟.L)) x, |𝒟.detLead m P x| ≤ 𝒟.ell := fun P x =>
    (𝒟.seec_lead_bound m (by linarith) P (hcov P).1 (hcov P).2 x).trans hlog
  have h1 : ∑ x, (𝒟.detLead m Pt x - 𝒟.detLead m ∅ x) ≤
      ∑ x, if 𝒟.near m Pt 16 {x} then 2 * 𝒟.ell else 0 := by
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with hx
    · linarith [(abs_le.mp (hb Pt x)).2, (abs_le.mp (hb ∅ x)).1]
    · rw [𝒟.seec_lead_far m hx, sub_self]
  refine h1.trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  calc _ ≤ 𝒟.ell ^ 5 * Pt.card * (2 * 𝒟.ell) :=
        mul_le_mul_of_nonneg_right (seec_card_near h m Pt (by norm_num) le_rfl) (by positivity)
    _ = _ := by ring

end GasData

/-! ### 3. The normalization -/

section

variable (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
  (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
  (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16)

include hT hd0 hd0_lt in
/-- Frozen sites and leading determinants: each seed has at most `C R²` of them, with a factor `C H^{d/2}` each. -/
theorem see_core_norm : GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
    ∀ Pt : Finset (Seed m 𝒟.L), 0 < 𝒟.seeNorm m Pt ∧ 𝒟.seeNorm m Pt ≤ Real.exp (𝒟.p * Pt.card) := by
  refine ((see_winCov_bounds M hM T hT ch K).and ((see_reg hT).and
    (see_const (fun 𝒟 => |Real.log 𝒟.chart.c₀| + M.dim) fun _ _ _ _ _ _ _ => rfl))).mono ?_
  rintro 𝒟 ⟨h1, h, h3⟩ m _ hm Pt
  have hl := h.ell_big
  have h0 : 0 < 𝒟.ell := by linarith
  have hd : (0 : ℝ) ≤ M.dim := Nat.cast_nonneg _
  have hd1 : (M.dim : ℝ) ≤ 𝒟.ell := by linarith [abs_nonneg (Real.log 𝒟.chart.c₀)]
  have hc1 : |Real.log 𝒟.chart.c₀| ≤ 𝒟.ell := by linarith
  have hn : (0 : ℝ) ≤ Pt.card := Nat.cast_nonneg _
  have hH : 0 < 𝒟.H := by rw [h.H_eq]; exact Real.exp_pos _
  have hb : 0 < 𝒟.b := by linarith [h.b_lo]
  have hπ : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hlogb : Real.log 𝒟.b ≤ 𝒟.ell + 1 := by
    have h4 := Real.log_le_log hb h.b_hi
    rw [Real.log_mul (by norm_num) hH.ne', h.H_eq, Real.log_exp] at h4
    linarith [Real.log_two_lt_d9]
  set A := 𝒟.chart.c₀ * (2 * Real.pi / 𝒟.b) ^ ((M.dim : ℝ) / 2) with hA
  have hq : 0 < 2 * Real.pi / 𝒟.b := by positivity
  have hA0 : 0 < A := mul_pos 𝒟.chart.c₀_pos (Real.rpow_pos_of_pos hq _)
  have hlogA : -Real.log A ≤ 𝒟.ell ^ 2 := by
    rw [hA, Real.log_mul 𝒟.chart.c₀_pos.ne' (Real.rpow_pos_of_pos hq _).ne', Real.log_rpow hq,
      Real.log_div (by positivity) hb.ne']
    have h4 := Real.log_nonneg hπ
    have h5 := (abs_le.mp hc1).1
    have h6 : (M.dim : ℝ) / 2 * (Real.log 𝒟.b - Real.log (2 * Real.pi)) ≤ 𝒟.ell / 2 * (𝒟.ell + 1) :=
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    nlinarith
  have hhole : ((𝒟.hole m Pt).card : ℝ) ≤ 𝒟.ell ^ 5 * Pt.card := seec_card_near h m Pt (by norm_num) (by norm_num)
  have h7 : (A ^ (𝒟.hole m Pt).card)⁻¹ ≤ Real.exp (𝒟.ell ^ 7 * Pt.card) := by
    have h8 : (A ^ (𝒟.hole m Pt).card)⁻¹ = Real.exp ((𝒟.hole m Pt).card * -Real.log A) := by
      rw [mul_neg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hA0]
    rw [h8]
    refine Real.exp_le_exp.mpr ?_
    calc ((𝒟.hole m Pt).card : ℝ) * -Real.log A ≤ (𝒟.hole m Pt).card * 𝒟.ell ^ 2 :=
          mul_le_mul_of_nonneg_left hlogA (Nat.cast_nonneg _)
      _ ≤ 𝒟.ell ^ 5 * Pt.card * 𝒟.ell ^ 2 := mul_le_mul_of_nonneg_right hhole (by positivity)
      _ = _ := by ring
  have h9 : (M.dim : ℝ) / 2 * ∑ x, (𝒟.detLead m Pt x - 𝒟.detLead m ∅ x) ≤ 𝒟.ell ^ 7 * Pt.card := by
    have h10 := 𝒟.seec_lead_sum m h (fun P => ⟨(h1 m hm P).1, (h1 m hm P).2.2⟩) Pt
    calc _ ≤ (M.dim : ℝ) / 2 * (2 * 𝒟.ell ^ 6 * Pt.card) := mul_le_mul_of_nonneg_left h10 (by positivity)
      _ ≤ 𝒟.ell / 2 * (2 * 𝒟.ell ^ 6 * Pt.card) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  have hpos : 0 < (A ^ (𝒟.hole m Pt).card)⁻¹ := by positivity
  unfold GasData.seeNorm
  refine ⟨mul_pos hpos (Real.exp_pos _), ?_⟩
  refine (mul_le_mul h7 (Real.exp_le_exp.mpr h9) (Real.exp_pos _).le (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h11 : 2 * 𝒟.ell ^ 7 ≤ 𝒟.p := by
    refine le_trans ?_ h.p_lo
    calc 2 * 𝒟.ell ^ 7 ≤ 𝒟.ell * 𝒟.ell ^ 7 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 𝒟.ell ^ 8 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right h11 hn]

end

end PCMMassGap
