-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeReserveGeom30B
import Mathlib

/-!
# Section 3, the core reserve: folding kernels to the torus

All operators of a step are foldings of kernels on `ℤ²` that commute with coarse translations
(`[SharpO4, p. 38]`).

* `foldT`: the folding of a summable function on `ℤ²`.
* `foldT_weighted`: weighted `ℓ¹` bounds pass to the folding.
* `foldT_comp`: the product of two folded kernels is the folding of the product.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

set_option linter.unusedSectionVars false

/-- Folding of a function on `ℤ²` to the torus of side `n`. -/
noncomputable def foldT (n : ℕ) (A : LatticeSite → ℝ) (y : TorusSite n) : ℝ :=
  ∑' k : LatticeSite, A (latAdd (liftSite y) (latScale (n : ℤ) k))

/-- All finite sums of `|A|` are at most `C`. -/
def AbsLe {ι : Type*} (A : ι → ℝ) (C : ℝ) : Prop := ∀ S : Finset ι, ∑ z ∈ S, |A z| ≤ C

namespace AbsLe

variable {ι : Type*} {A : ι → ℝ} {C : ℝ}

lemma nonneg (h : AbsLe A C) : 0 ≤ C := by simpa using h ∅

lemma summable_abs (h : AbsLe A C) : Summable fun z => |A z| :=
  summable_of_sum_le (fun _ => abs_nonneg _) h

lemma summable (h : AbsLe A C) : Summable A := h.summable_abs.of_abs

lemma tsum_abs_le (h : AbsLe A C) : ∑' z, |A z| ≤ C :=
  h.summable_abs.tsum_le_of_sum_le h

lemma of_le {B : ι → ℝ} (h : AbsLe A C) (hB : ∀ z, |B z| ≤ |A z|) : AbsLe B C :=
  fun S => (Finset.sum_le_sum fun z _ => hB z).trans (h S)

lemma comp_inj {κ : Type*} (h : AbsLe A C) {f : κ → ι} (hf : Function.Injective f) :
    AbsLe (fun k => A (f k)) C := by
  intro S
  rw [← Finset.sum_image (f := fun z => |A z|) (s := S) (g := f) fun a _ b _ hab => hf hab]
  exact h _

lemma sub {B : ι → ℝ} {C' : ℝ} (h : AbsLe A C) (h' : AbsLe B C') : AbsLe (fun z => A z - B z) (C + C') := by
  intro S
  calc ∑ z ∈ S, |A z - B z| ≤ ∑ z ∈ S, (|A z| + |B z|) := Finset.sum_le_sum fun z _ => abs_sub _ _
    _ ≤ C + C' := by rw [Finset.sum_add_distrib]; exact add_le_add (h S) (h' S)

lemma add {B : ι → ℝ} {C' : ℝ} (h : AbsLe A C) (h' : AbsLe B C') : AbsLe (fun z => A z + B z) (C + C') := by
  intro S
  calc ∑ z ∈ S, |A z + B z| ≤ ∑ z ∈ S, (|A z| + |B z|) := Finset.sum_le_sum fun z _ => abs_add_le _ _
    _ ≤ C + C' := by rw [Finset.sum_add_distrib]; exact add_le_add (h S) (h' S)

lemma of_weight {w : ι → ℝ} (h : ∀ S : Finset ι, ∑ z ∈ S, |A z| * w z ≤ C) (hw : ∀ z, 1 ≤ w z) :
    AbsLe A C := fun S =>
  (Finset.sum_le_sum fun z _ => le_mul_of_one_le_right (abs_nonneg _) (hw z)).trans (h S)

/-- Finitely many components together. -/
lemma fin_prod {I : Type*} [Fintype I] {f : I × ι → ℝ} {C : ℝ} (h : ∀ i, AbsLe (fun z => f (i, z)) C) :
    AbsLe f (Fintype.card I * C) := by
  intro S
  calc ∑ p ∈ S, |f p| ≤ ∑ p ∈ (Finset.univ : Finset I) ×ˢ S.image Prod.snd, |f p| :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun p hp => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hp⟩)
          fun _ _ _ => abs_nonneg _
    _ = ∑ i, ∑ z ∈ S.image Prod.snd, |f (i, z)| := Finset.sum_product _ _ _
    _ ≤ ∑ _i : I, C := Finset.sum_le_sum fun i _ => h i _
    _ = Fintype.card I * C := by simp

lemma mul_bdd {B : ι → ℝ} {C b : ℝ} (h : AbsLe A C) (hB : ∀ z, |B z| ≤ b) (hb : 0 ≤ b) :
    AbsLe (fun z => A z * B z) (C * b) := by
  intro S
  calc ∑ z ∈ S, |A z * B z| ≤ ∑ z ∈ S, |A z| * b := Finset.sum_le_sum fun z _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB z) (abs_nonneg _)
    _ ≤ C * b := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (h S) hb

lemma apply_le (h : AbsLe A C) (z : ι) : |A z| ≤ C := by simpa using h {z}

end AbsLe

section Fold

variable {n : ℕ} [NeZero n]

lemma projTorus_shift (y : TorusSite n) (k : LatticeSite) :
    projTorus n (latAdd (liftSite y) (latScale (n : ℤ) k)) = y := by
  ext <;> simp [projTorus, latAdd, latScale, liftSite]

lemma latAdd_inj (y : TorusSite n) :
    Function.Injective fun k : LatticeSite => latAdd (liftSite y) (latScale (n : ℤ) k) := by
  intro k k' h
  have : torusLatticeEquiv n (y, k) = torusLatticeEquiv n (y, k') := h
  exact (Prod.ext_iff.mp ((torusLatticeEquiv n).injective this)).2

/-- A sum over `ℤ²` as a sum over the torus of foldings. -/
lemma tsum_eq_sum_foldT {F : LatticeSite → ℝ} (hF : Summable F) :
    ∑' z, F z = ∑ y : TorusSite n, foldT n F y := by
  have hcomp : Summable (fun p : TorusSite n × LatticeSite => F (torusLatticeEquiv n p)) :=
    (torusLatticeEquiv n).summable_iff.mpr hF
  rw [← (torusLatticeEquiv n).tsum_eq, Summable.tsum_prod' hcomp (fun z => hcomp.prod_factor z),
    tsum_fintype]
  rfl

lemma abs_foldT_le {A : LatticeSite → ℝ} {C : ℝ} (hA : AbsLe A C) (y : TorusSite n) :
    |foldT n A y| ≤ foldT n (fun z => |A z|) y := by
  have h := (hA.comp_inj (latAdd_inj y)).summable_abs
  simpa only [Real.norm_eq_abs, foldT] using
    norm_tsum_le_tsum_norm (f := fun k => A (latAdd (liftSite y) (latScale (n : ℤ) k)))
      (by simpa only [Real.norm_eq_abs] using h)

/-- Weighted `ℓ¹` bounds pass to the folding. -/
lemma foldT_weighted {A : LatticeSite → ℝ} {w : TorusSite n → ℝ} (hw : ∀ y, 0 ≤ w y) {C : ℝ}
    (hA : ∀ S : Finset LatticeSite, ∑ z ∈ S, |A z| * w (projTorus n z) ≤ C) :
    ∑ y : TorusSite n, |foldT n A y| * w y ≤ C := by
  have hnn : ∀ z, 0 ≤ |A z| * w (projTorus n z) := fun z => mul_nonneg (abs_nonneg _) (hw _)
  have hs : Summable fun z => |A z| * w (projTorus n z) := summable_of_sum_le hnn hA
  have hle : ∑' z, |A z| * w (projTorus n z) ≤ C := hs.tsum_le_of_sum_le hA
  rw [tsum_eq_sum_foldT (n := n) hs] at hle
  refine (Finset.sum_le_sum fun y _ => ?_).trans hle
  unfold foldT
  simp_rw [projTorus_shift, tsum_mul_right]
  rcases (hw y).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero, mul_zero]
  · refine mul_le_mul_of_nonneg_right ?_ h0.le
    have h1 : Summable fun k : LatticeSite => |A (latAdd (liftSite y) (latScale (n : ℤ) k))| := by
      have h2 := hs.comp_injective (latAdd_inj y)
      have h3 : Summable fun k : LatticeSite => |A (latAdd (liftSite y) (latScale (n : ℤ) k))| * w y := by
        refine h2.congr fun k => ?_
        simp only [Function.comp, projTorus_shift]
      exact (summable_mul_right_iff h0.ne').mp h3
    simpa only [Real.norm_eq_abs] using
      norm_tsum_le_tsum_norm (f := fun k => A (latAdd (liftSite y) (latScale (n : ℤ) k)))
        (by simpa only [Real.norm_eq_abs] using h1)

lemma foldT_abs_sum_le {A : LatticeSite → ℝ} {C : ℝ} (hA : AbsLe A C) :
    ∑ y : TorusSite n, |foldT n A y| ≤ C := by
  have := foldT_weighted (n := n) (A := A) (w := fun _ => 1) (fun _ => zero_le_one) (C := C)
    (fun S => by simpa using hA S)
  simpa using this

lemma foldT_sub {A B : LatticeSite → ℝ} {C C' : ℝ} (hA : AbsLe A C) (hB : AbsLe B C') (y : TorusSite n) :
    foldT n A y - foldT n B y = foldT n (fun z => A z - B z) y :=
  (Summable.tsum_sub (hA.comp_inj (latAdd_inj y)).summable (hB.comp_inj (latAdd_inj y)).summable).symm

lemma foldT_congr {A B : LatticeSite → ℝ} (h : ∀ z, A z = B z) (y : TorusSite n) :
    foldT n A y = foldT n B y := by
  have : A = B := funext h
  rw [this]

/-- The folding read at any lift. -/
lemma foldT_proj (A : LatticeSite → ℝ) (z : LatticeSite) :
    ∑' k : LatticeSite, A (latAdd z (latScale (n : ℤ) k)) = foldT n A (projTorus n z) := by
  unfold foldT
  set k₀ : LatticeSite := (z.1 / (n : ℤ), z.2 / (n : ℤ))
  have hz : z = latAdd (liftSite (projTorus n z)) (latScale (n : ℤ) k₀) :=
    ((torusLatticeEquiv n).apply_symm_apply z).symm
  rw [← (Equiv.addLeft k₀).tsum_eq fun k => A (latAdd (liftSite (projTorus n z)) (latScale (n : ℤ) k))]
  refine tsum_congr fun k => congrArg A ?_
  conv_lhs => rw [hz]
  unfold latAdd latScale
  ext <;> simp only [Equiv.coe_addLeft, Prod.fst_add, Prod.snd_add] <;> ring

/-- A nonzero value of the folding comes from a nonzero value of the function. -/
lemma exists_of_foldT_ne_zero {A : LatticeSite → ℝ} {y : TorusSite n} (h : foldT n A y ≠ 0) :
    ∃ z, projTorus n z = y ∧ A z ≠ 0 := by
  by_contra hcon
  push Not at hcon
  refine h ?_
  unfold foldT
  have : ∀ k : LatticeSite, A (latAdd (liftSite y) (latScale (n : ℤ) k)) = 0 := fun k =>
    hcon _ (projTorus_shift y k)
  simp [this]

end Fold

/-- A kernel on `ℤ²` that commutes with the translations by `(n₁ k, n₂ k)`. -/
def ShiftInv (n₁ n₂ : ℕ) (B : LatticeSite → LatticeSite → ℝ) : Prop :=
  ∀ k z y : LatticeSite, B (latAdd z (latScale (n₁ : ℤ) k)) (latAdd y (latScale (n₂ : ℤ) k)) = B z y

/-- Folding in the column variable is folding in the row variable. -/
lemma foldT_transpose {n₁ n₂ : ℕ} {B : LatticeSite → LatticeSite → ℝ} (hB : ShiftInv n₁ n₂ B)
    (x : TorusSite n₁) (y : TorusSite n₂) :
    foldT n₂ (B (liftSite x)) y = foldT n₁ (fun z => B z (liftSite y)) x := by
  unfold foldT
  rw [← (Equiv.neg LatticeSite).tsum_eq]
  refine tsum_congr fun k => ?_
  have h := hB k (liftSite x) (latAdd (liftSite y) (latScale (n₂ : ℤ) (-k)))
  rw [Equiv.neg_apply, ← h]
  congr 1
  unfold latAdd latScale
  ext <;> simp

section Comp

variable {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]

/-- Summability of a product of two kernels over the middle variable and the periods. -/
lemma comp_summable {A : LatticeSite → ℝ} {B : LatticeSite → LatticeSite → ℝ} {a b : ℝ}
    (hA : AbsLe A a) (hBr : ∀ z, AbsLe (B z) b) (y : TorusSite n₂) :
    AbsLe (fun p : LatticeSite × LatticeSite =>
      A p.1 * B p.1 (latAdd (liftSite y) (latScale (n₂ : ℤ) p.2))) (a * b) := by
  intro S
  have hb : 0 ≤ b := (hBr 0).nonneg
  calc ∑ p ∈ S, |A p.1 * B p.1 (latAdd (liftSite y) (latScale (n₂ : ℤ) p.2))|
      ≤ ∑ p ∈ S.image Prod.fst ×ˢ S.image Prod.snd,
          |A p.1 * B p.1 (latAdd (liftSite y) (latScale (n₂ : ℤ) p.2))| :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun p hp => Finset.mem_product.mpr
            ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩) fun _ _ _ => abs_nonneg _
    _ = ∑ z ∈ S.image Prod.fst, |A z| *
          ∑ k ∈ S.image Prod.snd, |B z (latAdd (liftSite y) (latScale (n₂ : ℤ) k))| := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => abs_mul _ _
    _ ≤ ∑ z ∈ S.image Prod.fst, |A z| * b :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ((hBr z).comp_inj (latAdd_inj y) _)
          (abs_nonneg _)
    _ ≤ a * b := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hA _) hb

/-- The product of two folded kernels is the folding of the product. -/
lemma foldT_comp {A : LatticeSite → ℝ} {B : LatticeSite → LatticeSite → ℝ} {a b : ℝ}
    (hA : AbsLe A a) (hBr : ∀ z, AbsLe (B z) b) (hB : ShiftInv n₁ n₂ B) (y : TorusSite n₂) :
    ∑ z : TorusSite n₁, foldT n₁ A z * foldT n₂ (B (liftSite z)) y =
      foldT n₂ (fun y' => ∑' w, A w * B w y') y := by
  have hs := comp_summable (n₂ := n₂) hA hBr y
  have hs' := hs.summable
  have h1 : foldT n₂ (fun y' => ∑' w, A w * B w y') y =
      ∑' w, ∑' k : LatticeSite, A w * B w (latAdd (liftSite y) (latScale (n₂ : ℤ) k)) := by
    unfold foldT
    exact (Summable.tsum_comm' hs' (fun z => hs'.prod_factor z)
      (fun k => hs'.prod_symm.prod_factor k))
  rw [h1, tsum_eq_sum_foldT (n := n₁) hs'.prod]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold foldT
  rw [← tsum_mul_right]
  refine tsum_congr fun k => ?_
  dsimp only
  rw [tsum_mul_left]
  congr 1
  rw [← (Equiv.addRight k).tsum_eq fun l =>
    B (latAdd (liftSite z) (latScale (n₁ : ℤ) k)) (latAdd (liftSite y) (latScale (n₂ : ℤ) l))]
  refine tsum_congr fun l => ?_
  rw [← hB k (liftSite z) (latAdd (liftSite y) (latScale (n₂ : ℤ) l))]
  congr 1
  unfold latAdd latScale
  ext <;> simp only [Equiv.coe_addRight, Prod.fst_add, Prod.snd_add] <;> ring

lemma tsum_fintype_prod {I : Type*} [Fintype I] {f : I × LatticeSite → ℝ} (hf : Summable f) :
    ∑' p, f p = ∑ i, ∑' z, f (i, z) := by
  rw [hf.tsum_prod, tsum_fintype]

/-- The same with a finite component index. -/
lemma foldT_comp_fin {I : Type*} [Fintype I] {A : I → LatticeSite → ℝ}
    {B : I → LatticeSite → LatticeSite → ℝ} {a b : ℝ} (hA : ∀ i, AbsLe (A i) a)
    (hBr : ∀ i z, AbsLe (B i z) b) (hB : ∀ i, ShiftInv n₁ n₂ (B i)) (y : TorusSite n₂) :
    ∑ p : I × TorusSite n₁, foldT n₁ (A p.1) p.2 * foldT n₂ (B p.1 (liftSite p.2)) y =
      foldT n₂ (fun y' => ∑' p : I × LatticeSite, A p.1 p.2 * B p.1 p.2 y') y := by
  rw [Fintype.sum_prod_type]
  simp_rw [fun i => foldT_comp (hA i) (hBr i) (hB i) y]
  have hs : ∀ i, Summable fun p : LatticeSite × LatticeSite =>
      A i p.1 * B i p.1 (latAdd (liftSite y) (latScale (n₂ : ℤ) p.2)) := fun i =>
    (comp_summable (n₂ := n₂) (hA i) (hBr i) y).summable
  have hp : ∀ y', Summable fun p : I × LatticeSite => A p.1 p.2 * B p.1 p.2 y' := fun y' =>
    (AbsLe.fin_prod (C := a * b) (f := fun p : I × LatticeSite => A p.1 p.2 * B p.1 p.2 y') fun i =>
      (hA i).mul_bdd (fun w => (hBr i w).apply_le y') (hBr i 0).nonneg).summable
  unfold foldT
  simp_rw [fun y' => tsum_fintype_prod (hp y')]
  rw [Summable.tsum_finsetSum]
  intro i _
  exact (hs i).prod_symm.prod

/-- `ℓ¹` bound for a product of kernels. -/
lemma comp_absLe {ι κ : Type*} {A : ι → ℝ} {B : ι → κ → ℝ} {a b : ℝ} (hA : AbsLe A a)
    (hBr : ∀ z, AbsLe (B z) b) (hb : 0 ≤ b) : AbsLe (fun y => ∑' w, A w * B w y) (a * b) := by
  intro S
  have h1 : ∀ y, AbsLe (fun w => A w * B w y) (a * b) := fun y =>
    hA.mul_bdd (fun w => (hBr w).apply_le y) hb
  calc ∑ y ∈ S, |∑' w, A w * B w y| ≤ ∑ y ∈ S, ∑' w, |A w * B w y| :=
        Finset.sum_le_sum fun y _ => by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun w => A w * B w y)
            (by simpa only [Real.norm_eq_abs] using (h1 y).summable_abs)
    _ = ∑' w, ∑ y ∈ S, |A w * B w y| :=
        (Summable.tsum_finsetSum fun y _ => (h1 y).summable_abs).symm
    _ ≤ a * b := by
        refine Real.tsum_le_of_sum_le (fun w => Finset.sum_nonneg fun _ _ => abs_nonneg _) fun U => ?_
        calc ∑ w ∈ U, ∑ y ∈ S, |A w * B w y| ≤ ∑ w ∈ U, |A w| * b := Finset.sum_le_sum fun w _ => by
              simp_rw [abs_mul]
              rw [← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left (hBr w S) (abs_nonneg _)
          _ ≤ a * b := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hA U) hb

lemma foldT_add {n : ℕ} [NeZero n] {A B : LatticeSite → ℝ} {C C' : ℝ} (hA : AbsLe A C) (hB : AbsLe B C')
    (y : TorusSite n) : foldT n A y + foldT n B y = foldT n (fun z => A z + B z) y :=
  (Summable.tsum_add (hA.comp_inj (latAdd_inj y)).summable (hB.comp_inj (latAdd_inj y)).summable).symm

end Comp

/-! ### Cutting a kernel -/

section Cut

variable {A : LatticeSite → ℝ} {d : LatticeSite → ℝ} {μ C : ℝ} {cut : LatticeSite → Prop}

lemma AbsLe.of_cut (h : AbsLe A C) : AbsLe (fun z => if cut z then A z else 0) C :=
  h.of_le fun z => by split_ifs <;> simp

/-- The part of a kernel beyond the distance `ρ` is exponentially small. -/
lemma AbsLe.tail (hμ : 0 ≤ μ) (h : ∀ S : Finset LatticeSite, ∑ z ∈ S, |A z| * Real.exp (μ * d z) ≤ C)
    {ρ : ℝ} (hcut : ∀ z, ¬cut z → ρ ≤ d z) :
    AbsLe (fun z => (if cut z then A z else 0) - A z) (C * Real.exp (-(μ * ρ))) := by
  intro S
  calc ∑ z ∈ S, |(if cut z then A z else 0) - A z|
      ≤ ∑ z ∈ S, |A z| * Real.exp (μ * d z) * Real.exp (-(μ * ρ)) := Finset.sum_le_sum fun z _ => by
        rw [mul_assoc, ← Real.exp_add]
        split_ifs with hz
        · rw [sub_self, abs_zero]; positivity
        · rw [zero_sub, abs_neg]
          refine le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp ?_)
          have := mul_le_mul_of_nonneg_left (hcut z hz) hμ
          linarith
    _ ≤ C * Real.exp (-(μ * ρ)) := by
        rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (h S) (Real.exp_pos _).le

end Cut

end PCMMassGap
