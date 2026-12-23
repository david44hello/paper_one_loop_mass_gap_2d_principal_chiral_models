-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.SharpO4Defs
public import Mathlib

/-!
# Block operators, part 1: the ring of summable kernels on the square lattice

A translation invariant operator on `ℤ²` is a summable function `f`, acting by the matrix `f (v - u)` (row `u`, column `v`). Composition
is the convolution, the adjoint is the reflection `f (-x)`. So all operators of `[SharpO4, Section 4]` are elements of, or matrices over,
one commutative ring with an involution, `BKer`. A coarse operator is embedded in the fine lattice by `BKer.up L`, and a product
coarse to fine to coarse is read on the sublattice by `BKer.dn L`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

/-- Summable real kernels on the square lattice. -/
@[ext] structure BKer where
  /-- The kernel as a function of the displacement. -/
  val : LatticeSite → ℝ
  summ : Summable fun x => |val x|

namespace BKer

instance : CoeFun BKer fun _ => LatticeSite → ℝ := ⟨BKer.val⟩

lemma ext_iff' {f g : BKer} : f = g ↔ ∀ x, f x = g x :=
  ⟨fun h x => by rw [h], fun h => BKer.ext (funext h)⟩

lemma summable (f : BKer) : Summable fun x => f x := f.summ.of_abs

lemma summable_pair (f g : BKer) :
    Summable fun p : LatticeSite × LatticeSite => |f p.1| * |g (p.2 - p.1)| := by
  have h := f.summ.mul_of_nonneg g.summ (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  let e : LatticeSite × LatticeSite ≃ LatticeSite × LatticeSite :=
    { toFun := fun p => (p.1, p.2 - p.1)
      invFun := fun p => (p.1, p.2 + p.1)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  exact (e.summable_iff (f := fun q : LatticeSite × LatticeSite => |f q.1| * |g q.2|)).2 h

lemma summable_conv (f g : BKer) (x : LatticeSite) : Summable fun z => f z * g (x - z) := by
  have h := (summable_pair f g).prod_symm.prod_factor x
  refine Summable.of_abs (h.congr fun z => ?_)
  simp [abs_mul]

/-- Convolution of two kernels: composition of the operators. -/
noncomputable def conv (f g : BKer) : BKer where
  val x := ∑' z, f z * g (x - z)
  summ := by
    have h := (summable_pair f g).prod_symm
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => ?_) h.prod
    have h1 := (summable_conv f g x).abs
    calc |∑' z, f z * g (x - z)| ≤ ∑' z, |f z * g (x - z)| := by
          simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun z => f z * g (x - z)) (by simpa using h1)
      _ = _ := by simp [abs_mul]

instance : Zero BKer := ⟨⟨fun _ => 0, by simp⟩⟩
instance : Add BKer := ⟨fun f g => ⟨fun x => f x + g x,
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun _ => abs_add_le _ _) (f.summ.add g.summ)⟩⟩
instance : Neg BKer := ⟨fun f => ⟨fun x => -f x, by simpa using f.summ⟩⟩
noncomputable instance : Mul BKer := ⟨conv⟩

/-- The kernel of the translation by `v`. -/
def sh (v : LatticeSite) : BKer where
  val x := if x = v then 1 else 0
  summ := summable_of_ne_finset_zero (s := {v}) fun x hx => by simp [Finset.mem_singleton.not.1 hx]

instance : One BKer := ⟨sh 0⟩

@[simp] lemma zero_apply (x : LatticeSite) : (0 : BKer) x = 0 := rfl
@[simp] lemma add_apply (f g : BKer) (x : LatticeSite) : (f + g) x = f x + g x := rfl
@[simp] lemma neg_apply (f : BKer) (x : LatticeSite) : (-f) x = -f x := rfl
lemma mul_apply (f g : BKer) (x : LatticeSite) : (f * g) x = ∑' z, f z * g (x - z) := rfl
lemma sh_apply (v x : LatticeSite) : sh v x = if x = v then 1 else 0 := rfl
lemma one_apply (x : LatticeSite) : (1 : BKer) x = if x = 0 then 1 else 0 := rfl

lemma sh_mul_apply (v : LatticeSite) (f : BKer) (x : LatticeSite) : (sh v * f) x = f (x - v) := by
  rw [mul_apply, tsum_eq_single v (fun z hz => by simp [sh_apply, hz])]
  simp [sh_apply]

lemma mul_comm' (f g : BKer) : f * g = g * f := by
  ext x
  rw [mul_apply, mul_apply, ← (Equiv.subLeft x).tsum_eq]
  exact tsum_congr fun z => by simp [mul_comm]

lemma mul_assoc' (f g k : BKer) : f * g * k = f * (g * k) := by
  ext x
  simp only [mul_apply]
  have hb : ∃ B, ∀ y, |k y| ≤ B := by
    refine ⟨∑' y, |k y|, fun y => k.summ.le_tsum y fun _ _ => abs_nonneg _⟩
  obtain ⟨B, hB⟩ := hb
  have hs : Summable fun p : LatticeSite × LatticeSite => f p.1 * g (p.2 - p.1) * k (x - p.2) := by
    refine Summable.of_norm_bounded ((summable_pair f g).mul_right B) fun p => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (by positivity)
  calc ∑' z, (∑' y, f y * g (z - y)) * k (x - z)
      = ∑' z, ∑' y, f y * g (z - y) * k (x - z) := tsum_congr fun z => (tsum_mul_right).symm
    _ = ∑' y, ∑' z, f y * g (z - y) * k (x - z) := (Summable.tsum_comm (f := fun y z => f y * g (z - y) * k (x - z)) hs)
    _ = ∑' y, f y * ∑' w, g w * k (x - y - w) := tsum_congr fun y => by
        rw [← tsum_mul_left, ← (Equiv.addRight y).tsum_eq]
        refine tsum_congr fun w => ?_
        simp only [Equiv.coe_addRight, add_sub_cancel_right]
        rw [show x - (w + y) = x - y - w by abel]; ring

noncomputable instance : CommRing BKer where
  add_assoc f g k := by ext x; simp [add_assoc]
  zero_add f := by ext x; simp
  add_zero f := by ext x; simp
  add_comm f g := by ext x; simp [add_comm]
  neg_add_cancel f := by ext x; simp
  mul_assoc := mul_assoc'
  one_mul f := by ext x; exact (sh_mul_apply 0 f x).trans (by simp)
  mul_one f := by rw [mul_comm']; ext x; exact (sh_mul_apply 0 f x).trans (by simp)
  left_distrib f g k := by
    ext x
    simp only [mul_apply, add_apply, mul_add]
    exact (summable_conv f g x).tsum_add (summable_conv f k x)
  right_distrib f g k := by
    ext x
    simp only [mul_apply, add_apply, add_mul]
    exact (summable_conv f k x).tsum_add (summable_conv g k x)
  zero_mul f := by ext x; simp [mul_apply]
  mul_zero f := by ext x; simp [mul_apply]
  mul_comm := mul_comm'
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] lemma sub_apply (f g : BKer) (x : LatticeSite) : (f - g) x = f x - g x := by
  rw [sub_eq_add_neg, add_apply, neg_apply, sub_eq_add_neg]

lemma mul_apply' (f g : BKer) (x : LatticeSite) : (f * g) x = ∑' z, f (x - z) * g z := by
  rw [mul_comm, mul_apply]; exact tsum_congr fun z => mul_comm _ _

@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (F : ι → BKer) (x : LatticeSite) :
    (∑ i ∈ s, F i) x = ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Reflection: the adjoint operator. -/
def refl (f : BKer) : BKer := ⟨fun x => f (-x), (Equiv.neg LatticeSite).summable_iff.2 f.summ⟩

lemma refl_apply (f : BKer) (x : LatticeSite) : refl f x = f (-x) := rfl

noncomputable instance : StarRing BKer where
  star := refl
  star_involutive f := by ext x; simp [refl_apply]
  star_mul f g := by
    ext x
    change (f * g) (-x) = (refl g * refl f) x
    rw [mul_comm (refl g), mul_apply, mul_apply, ← (Equiv.neg LatticeSite).tsum_eq]
    exact tsum_congr fun z => by
      simp only [Equiv.neg_apply, refl_apply]
      rw [show -(x - z) = -x - -z by abel]
  star_add f g := by ext x; rfl

@[simp] lemma star_apply (f : BKer) (x : LatticeSite) : (star f) x = f (-x) := rfl

lemma star_mul_apply (f g : BKer) (x : LatticeSite) : (star f * g) x = ∑' z, f z * g (x + z) := by
  rw [mul_apply, ← (Equiv.neg LatticeSite).tsum_eq]
  exact tsum_congr fun z => by simp

lemma sh_mul_sh (v w : LatticeSite) : sh v * sh w = sh (v + w) := by
  ext x
  rw [sh_mul_apply, sh_apply, sh_apply]
  simp [sub_eq_iff_eq_add, add_comm]

@[simp] lemma star_sh (v : LatticeSite) : star (sh v) = sh (-v) := by
  ext x; simp [sh_apply, neg_eq_iff_eq_neg]

lemma sh_zero : sh 0 = 1 := rfl

/-- Multiplication by a real number. -/
def cst (r : ℝ) : BKer where
  val x := if x = 0 then r else 0
  summ := summable_of_ne_finset_zero (s := {0}) fun x hx => by simp [Finset.mem_singleton.not.1 hx]

lemma cst_apply (r : ℝ) (x : LatticeSite) : cst r x = if x = 0 then r else 0 := rfl

lemma cst_mul_apply (r : ℝ) (f : BKer) (x : LatticeSite) : (cst r * f) x = r * f x := by
  rw [mul_apply, tsum_eq_single 0 (fun z hz => by simp [cst_apply, hz])]
  simp [cst_apply]

lemma cst_one : cst 1 = 1 := rfl
lemma cst_zero : cst 0 = 0 := by ext x; simp [cst_apply]
lemma cst_mul (r s : ℝ) : cst (r * s) = cst r * cst s := by
  ext x; rw [cst_mul_apply, cst_apply, cst_apply]; split_ifs <;> simp
lemma cst_add (r s : ℝ) : cst (r + s) = cst r + cst s := by
  ext x; rw [add_apply, cst_apply, cst_apply, cst_apply]; split_ifs <;> simp
lemma cst_neg (r : ℝ) : cst (-r) = -cst r := by
  ext x; rw [neg_apply, cst_apply, cst_apply]; split_ifs <;> simp
lemma cst_sub (r s : ℝ) : cst (r - s) = cst r - cst s := by
  rw [sub_eq_add_neg, cst_add, cst_neg, sub_eq_add_neg]
@[simp] lemma star_cst (r : ℝ) : star (cst r) = cst r := by ext x; simp [cst_apply]

/-! ### Differences and the Laplacian -/

/-- The forward difference `(d_k f)(u) = f (u + e_k) - f u`, as a kernel. -/
noncomputable def dd (k : Fin 2) : BKer := sh (unitAxisStep k) - 1

lemma dd_mul_apply (k : Fin 2) (f : BKer) (x : LatticeSite) : (dd k * f) x = f (x - unitAxisStep k) - f x := by
  rw [dd, sub_mul, one_mul, sub_apply, sh_mul_apply]

/-- The nearest neighbor precision `-Δ = d* d`. -/
noncomputable def lap : BKer := ∑ k, star (dd k) * dd k

lemma lap_apply (x y : LatticeSite) : lap (y - x) = discreteLaplacian2D x y := by
  have h : ∀ k, star (dd k) * dd k = 1 + 1 - sh (unitAxisStep k) - sh (-unitAxisStep k) := fun k => by
    have h1 : sh (-unitAxisStep k) * sh (unitAxisStep k) = 1 := by rw [sh_mul_sh, neg_add_cancel, sh_zero]
    have h2 : star (dd k) = sh (-unitAxisStep k) - 1 := by simp [dd]
    rw [h2, dd]; linear_combination h1
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  simp only [lap, h, Fin.sum_univ_two, add_apply, sub_apply, one_apply, sh_apply, discreteLaplacian2D, unitAxisStep]
  simp only [Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, Prod.neg_mk]
  by_cases h0 : x1 = y1 ∧ x2 = y2
  · obtain ⟨rfl, rfl⟩ := h0; norm_num
  · have h1 : ¬(y1 - x1 = 0 ∧ y2 - x2 = 0) := fun hh => h0 ⟨by omega, by omega⟩
    simp only [h0, h1, ite_false]
    by_cases h2 : |x1 - y1| + |x2 - y2| = 1
    · rw [ite_eq_left h2]
      have h3 : (y1 - x1 = 1 ∧ y2 - x2 = 0) ∨ (y1 - x1 = -1 ∧ y2 - x2 = 0) ∨ (y1 - x1 = 0 ∧ y2 - x2 = 1) ∨
          (y1 - x1 = 0 ∧ y2 - x2 = -1) := by
        rcases abs_cases (x1 - y1) with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases (x2 - y2) with ⟨b, _⟩ | ⟨b, _⟩ <;> omega
      rcases h3 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]
    · rw [ite_eq_right h2]
      have h3 : ¬(y1 - x1 = 1 ∧ y2 - x2 = 0) := fun hh => h2 (by
        rw [show x1 - y1 = -1 by omega, show x2 - y2 = 0 by omega]; rfl)
      have h4 : ¬(y1 - x1 = -1 ∧ y2 - x2 = 0) := fun hh => h2 (by
        rw [show x1 - y1 = 1 by omega, show x2 - y2 = 0 by omega]; rfl)
      have h5 : ¬(y1 - x1 = 0 ∧ y2 - x2 = 1) := fun hh => h2 (by
        rw [show x1 - y1 = 0 by omega, show x2 - y2 = -1 by omega]; rfl)
      have h6 : ¬(y1 - x1 = 0 ∧ y2 - x2 = -1) := fun hh => h2 (by
        rw [show x1 - y1 = 0 by omega, show x2 - y2 = 1 by omega]; rfl)
      simp [h3, h4, h5, h6]

/-! ### The two scales -/

/-- Position on the fine lattice of the coarse site `y`. -/
def pos (L : ℕ) (y : LatticeSite) : LatticeSite := ((L : ℤ) * y.1, (L : ℤ) * y.2)

lemma pos_add (L : ℕ) (y z : LatticeSite) : pos L (y + z) = pos L y + pos L z := by
  ext <;> simp [pos, mul_add]
lemma pos_sub (L : ℕ) (y z : LatticeSite) : pos L (y - z) = pos L y - pos L z := by
  ext <;> simp [pos, mul_sub]
lemma pos_neg (L : ℕ) (y : LatticeSite) : pos L (-y) = -pos L y := by
  ext <;> simp [pos]
lemma pos_zero (L : ℕ) : pos L 0 = 0 := by ext <;> simp [pos]

section TwoScales

variable (L : ℕ) [NeZero L]

lemma pos_injective : Function.Injective (pos L) := by
  intro y z h
  have hL : (L : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne L
  simp only [pos, Prod.mk.injEq, mul_right_inj' hL] at h
  exact Prod.ext h.1 h.2

/-- The coarse kernel `F` on the fine lattice: `F y` at the site `L y`, zero elsewhere. -/
noncomputable def upFun (F : BKer) : BKer where
  val := Function.extend (pos L) F 0
  summ := by
    have h : (fun x => |Function.extend (pos L) F.val 0 x|) = Function.extend (pos L) (fun y => |F y|) 0 := by
      ext x
      by_cases hx : ∃ y, pos L y = x
      · obtain ⟨y, rfl⟩ := hx
        rw [(pos_injective L).extend_apply, (pos_injective L).extend_apply]
      · rw [Function.extend_apply' _ _ _ hx, Function.extend_apply' _ _ _ hx]; simp
    change Summable fun x => |Function.extend (pos L) F.val 0 x|
    rw [h]
    exact (summable_extend_zero (pos_injective L)).2 F.summ

lemma upFun_pos (F : BKer) (y : LatticeSite) : upFun L F (pos L y) = F y := (pos_injective L).extend_apply _ _ _

lemma upFun_off (F : BKer) {x : LatticeSite} (hx : ∀ y, pos L y ≠ x) : upFun L F x = 0 := by
  have h : ¬∃ y, pos L y = x := fun ⟨y, hy⟩ => hx y hy
  exact Function.extend_apply' _ _ _ h

/-- A sum against a coarse kernel is a sum over the coarse lattice. -/
lemma upFun_mul_apply (F g : BKer) (x : LatticeSite) : (upFun L F * g) x = ∑' y, F y * g (x - pos L y) := by
  rw [mul_apply, ← (pos_injective L).tsum_eq]
  · exact tsum_congr fun y => by rw [upFun_pos]
  · intro z hz
    by_contra h
    refine hz ?_
    have h2 : upFun L F z = 0 := upFun_off L F fun y hy => h ⟨y, hy⟩
    simp only [h2, zero_mul]

/-- The embedding of the coarse operators in the fine ones, a ring homomorphism. -/
noncomputable def upAux : BKer →+* BKer where
  toFun := upFun L
  map_one' := by
    ext x
    by_cases hx : ∃ y, pos L y = x
    · obtain ⟨y, rfl⟩ := hx
      rw [upFun_pos, one_apply, one_apply]
      have h : pos L y = 0 ↔ y = 0 := by
        constructor
        · intro h; exact pos_injective L (h.trans (pos_zero L).symm)
        · intro h; rw [h, pos_zero]
      by_cases hy : y = 0
      · rw [ite_eq_left hy, ite_eq_left (h.2 hy)]
      · rw [ite_eq_right hy, ite_eq_right fun h0 => hy (h.1 h0)]
    · have h : ∀ y, pos L y ≠ x := fun y hy => hx ⟨y, hy⟩
      rw [upFun_off L _ h, one_apply, ite_eq_right fun h0 => h 0 (by rw [pos_zero, h0])]
  map_mul' F G := by
    ext x
    rw [upFun_mul_apply]
    by_cases hx : ∃ y, pos L y = x
    · obtain ⟨y, rfl⟩ := hx
      rw [upFun_pos, mul_apply]
      exact tsum_congr fun z => by rw [← pos_sub, upFun_pos]
    · have h : ∀ y, pos L y ≠ x := fun y hy => hx ⟨y, hy⟩
      rw [upFun_off L _ h]
      have h1 : ∀ z, F z * upFun L G (x - pos L z) = 0 := fun z => by
        rw [upFun_off L G (fun y hy => h (y + z) (by rw [pos_add, hy]; abel)), mul_zero]
      simp only [h1, tsum_zero]
  map_zero' := by
    ext x
    by_cases hx : ∃ y, pos L y = x
    · obtain ⟨y, rfl⟩ := hx; rw [upFun_pos]; rfl
    · rw [upFun_off L _ fun y hy => hx ⟨y, hy⟩]; rfl
  map_add' F G := by
    ext x
    by_cases hx : ∃ y, pos L y = x
    · obtain ⟨y, rfl⟩ := hx; rw [add_apply, upFun_pos, upFun_pos, upFun_pos]; rfl
    · have h : ∀ y, pos L y ≠ x := fun y hy => hx ⟨y, hy⟩
      rw [add_apply, upFun_off L _ h, upFun_off L _ h, upFun_off L _ h, add_zero]

/-- Restriction of a kernel to the coarse sublattice. -/
def dnFun (f : BKer) : BKer := ⟨fun y => f (pos L y), f.summ.comp_injective (pos_injective L)⟩

/-- `dnFun` as an additive homomorphism. -/
def dnAux : BKer →+ BKer where
  toFun := dnFun L
  map_zero' := rfl
  map_add' _ _ := rfl

end TwoScales

/-- The embedding of the coarse operators in the fine ones at block size `L`: the value `F y` at the site `L y`, zero elsewhere. It is a ring
homomorphism. (The identity for `L = 0`, so that no algebraic rule needs a condition on `L`.) -/
noncomputable def up (L : ℕ) : BKer →+* BKer := if h : L = 0 then RingHom.id BKer else @upAux L ⟨h⟩

/-- Restriction of a kernel to the coarse sublattice: the kernel of a product coarse to fine to coarse. (The identity for `L = 0`.) -/
noncomputable def dn (L : ℕ) : BKer →+ BKer := if h : L = 0 then AddMonoidHom.id BKer else @dnAux L ⟨h⟩

variable {L : ℕ}

lemma up_eq (hL : L ≠ 0) (F : BKer) : up L F = @upFun L ⟨hL⟩ F := by rw [up, dite_eq_right hL]; rfl

lemma dn_apply (hL : L ≠ 0) (f : BKer) (y : LatticeSite) : dn L f y = f (pos L y) := by rw [dn, dite_eq_right hL]; rfl

lemma up_pos (hL : L ≠ 0) (F : BKer) (y : LatticeSite) : up L F (pos L y) = F y := by
  rw [up_eq hL]; exact @upFun_pos L ⟨hL⟩ F y

lemma up_off (hL : L ≠ 0) (F : BKer) {x : LatticeSite} (hx : ∀ y, pos L y ≠ x) : up L F x = 0 := by
  rw [up_eq hL]; exact @upFun_off L ⟨hL⟩ F x hx

lemma up_mul_apply (hL : L ≠ 0) (F g : BKer) (x : LatticeSite) : (up L F * g) x = ∑' y, F y * g (x - pos L y) := by
  rw [up_eq hL]; exact @upFun_mul_apply L ⟨hL⟩ F g x

variable (L)

@[simp] lemma star_up (F : BKer) : star (up L F) = up L (star F) := by
  by_cases hL : L = 0
  · subst hL; simp [up]
  ext x
  rw [star_apply]
  by_cases hx : ∃ y, pos L y = x
  · obtain ⟨y, rfl⟩ := hx; rw [← pos_neg, up_pos hL, up_pos hL, star_apply]
  · have h : ∀ y, pos L y ≠ x := fun y hy => hx ⟨y, hy⟩
    rw [up_off hL _ h, up_off hL _ fun y hy => h (-y) (by rw [pos_neg, hy, neg_neg])]

@[simp] lemma star_dn (f : BKer) : star (dn L f) = dn L (star f) := by
  by_cases hL : L = 0
  · subst hL; simp [dn]
  ext y; simp [dn_apply hL, pos_neg]

lemma dn_up_mul (F g : BKer) : dn L (up L F * g) = F * dn L g := by
  by_cases hL : L = 0
  · subst hL; simp [dn, up]
  ext y
  rw [dn_apply hL, up_mul_apply hL, mul_apply]
  exact tsum_congr fun z => by rw [dn_apply hL, pos_sub]

lemma dn_mul_up (F g : BKer) : dn L (g * up L F) = dn L g * F := by rw [mul_comm, dn_up_mul, mul_comm]

lemma dn_up (F : BKer) : dn L (up L F) = F := by
  by_cases hL : L = 0
  · subst hL; simp [dn, up]
  ext y; rw [dn_apply hL, up_pos hL]

lemma dn_one : dn L 1 = 1 := by
  have h := dn_up L 1
  rwa [map_one] at h

end BKer

end PCMMassGap
