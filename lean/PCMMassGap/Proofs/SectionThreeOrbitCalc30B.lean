-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib

/-!
# Section 3, the canonical orbit: absolutely summable polynomials in the fields

`v1.tex` lines 1167-1228 expand the vertices of one block step in the fields. Every coefficient is a
polynomial with exponentially decaying kernels. This file contains the calculus of these polynomials.

* `Fam`: a family of monomials with coefficients. The index type is arbitrary, so sums, products and
  kernel sums of families are again families without any bookkeeping.
* `pairNorm A`: the norm `max |x| |y| + A |x - y|` on pairs. It is submultiplicative. A bound in this
  norm for a pair of depths `(h, h + 1)` with `A` of order `L ^ h` contains the size of the
  coefficients and their history differences.
* `TayAt`: a function of the fields has a Taylor expansion at zero whose coefficients are families with a
  weighted bound, and a remainder that is measured in the same weighted supremum norm.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

/-! ### 1. Pairs of numbers -/

/-- Pairs of real numbers with the componentwise operations. -/
abbrev RPair := ℝ × ℝ

/-- The norm `max |x| |y| + A |x - y|`. -/
noncomputable def pairNorm (A : ℝ) (x : RPair) : ℝ := ‖x‖ + A * |x.1 - x.2|

section PairNorm

variable {A : ℝ}

lemma pairNorm_nonneg (hA : 0 ≤ A) (x : RPair) : 0 ≤ pairNorm A x := by
  unfold pairNorm; positivity

lemma norm_le_pairNorm (hA : 0 ≤ A) (x : RPair) : ‖x‖ ≤ pairNorm A x := by
  unfold pairNorm; nlinarith [mul_nonneg hA (abs_nonneg (x.1 - x.2))]

lemma diff_le_pairNorm (x : RPair) : A * |x.1 - x.2| ≤ pairNorm A x := by
  unfold pairNorm; linarith [norm_nonneg x]

@[simp] lemma pairNorm_zero : pairNorm A 0 = 0 := by simp [pairNorm]

lemma pairNorm_diag (r : ℝ) : pairNorm A (r, r) = |r| := by simp [pairNorm, Prod.norm_def]

lemma pairNorm_one : pairNorm A (1 : RPair) = 1 :=
  (pairNorm_diag (A := A) 1).trans abs_one

lemma pairNorm_neg (x : RPair) : pairNorm A (-x) = pairNorm A x := by
  unfold pairNorm
  rw [norm_neg, Prod.fst_neg, Prod.snd_neg, neg_sub_neg, abs_sub_comm]

lemma pairNorm_add_le (hA : 0 ≤ A) (x y : RPair) :
    pairNorm A (x + y) ≤ pairNorm A x + pairNorm A y := by
  unfold pairNorm
  have h1 := norm_add_le x y
  have h2 : |(x + y).1 - (x + y).2| ≤ |x.1 - x.2| + |y.1 - y.2| := by
    have : (x + y).1 - (x + y).2 = (x.1 - x.2) + (y.1 - y.2) := by
      rw [Prod.fst_add, Prod.snd_add]; ring
    rw [this]; exact abs_add_le _ _
  nlinarith [mul_le_mul_of_nonneg_left h2 hA]

lemma pairNorm_smul (r : ℝ) (x : RPair) : pairNorm A (r • x) = |r| * pairNorm A x := by
  unfold pairNorm
  have : (r • x).1 - (r • x).2 = r * (x.1 - x.2) := by
    rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul]; ring
  rw [this, norm_smul, Real.norm_eq_abs, abs_mul]; ring

lemma pairNorm_mul_le (hA : 0 ≤ A) (x y : RPair) :
    pairNorm A (x * y) ≤ pairNorm A x * pairNorm A y := by
  unfold pairNorm
  have h1 : ‖x * y‖ ≤ ‖x‖ * ‖y‖ := norm_mul_le x y
  have hx1 : |x.1| ≤ ‖x‖ := norm_fst_le x
  have hy2 : |y.2| ≤ ‖y‖ := norm_snd_le y
  have h2 : |(x * y).1 - (x * y).2| ≤ ‖x‖ * |y.1 - y.2| + |x.1 - x.2| * ‖y‖ := by
    have : (x * y).1 - (x * y).2 = x.1 * (y.1 - y.2) + (x.1 - x.2) * y.2 := by
      rw [Prod.fst_mul, Prod.snd_mul]; ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    gcongr
  have h3 := mul_le_mul_of_nonneg_left h2 hA
  have h4 : 0 ≤ (A * |x.1 - x.2|) * (A * |y.1 - y.2|) := by positivity
  nlinarith

lemma pairNorm_sum_le (hA : 0 ≤ A) {κ : Type*} (S : Finset κ) (f : κ → RPair) :
    pairNorm A (∑ k ∈ S, f k) ≤ ∑ k ∈ S, pairNorm A (f k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert k S hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (pairNorm_add_le hA _ _).trans (by linarith)

lemma pairNorm_prod_le (hA : 0 ≤ A) {κ : Type*} (S : Finset κ) (f : κ → RPair) :
    pairNorm A (∏ k ∈ S, f k) ≤ ∏ k ∈ S, pairNorm A (f k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [pairNorm_one]
  | insert k S hk ih =>
    rw [Finset.prod_insert hk, Finset.prod_insert hk]
    exact (pairNorm_mul_le hA _ _).trans
      (mul_le_mul_of_nonneg_left ih (pairNorm_nonneg hA _))

lemma continuous_pairNorm : Continuous (pairNorm A) := by
  unfold pairNorm; fun_prop

lemma summable_of_pairNorm {κ : Type*} (hA : 0 ≤ A) {f : κ → RPair}
    (hf : Summable fun k => pairNorm A (f k)) : Summable f :=
  Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => norm_le_pairNorm hA (f k)) hf)

lemma pairNorm_tsum_le {κ : Type*} (hA : 0 ≤ A) {f : κ → RPair}
    (hf : Summable fun k => pairNorm A (f k)) :
    pairNorm A (∑' k, f k) ≤ ∑' k, pairNorm A (f k) := by
  have h1 : Filter.Tendsto (fun S : Finset κ => pairNorm A (∑ k ∈ S, f k)) Filter.atTop
      (nhds (pairNorm A (∑' k, f k))) :=
    (continuous_pairNorm.tendsto _).comp (summable_of_pairNorm hA hf).hasSum
  exact le_of_tendsto h1 (Filter.Eventually.of_forall fun S =>
    (pairNorm_sum_le hA S f).trans (hf.sum_le_tsum S fun k _ => pairNorm_nonneg hA _))

lemma pairNorm_tsum_le_of_sum_le {κ : Type*} (hA : 0 ≤ A) {f : κ → RPair} {B : ℝ}
    (hf : ∀ S : Finset κ, ∑ k ∈ S, pairNorm A (f k) ≤ B) : pairNorm A (∑' k, f k) ≤ B := by
  have hs : Summable fun k => pairNorm A (f k) :=
    summable_of_sum_le (fun k => pairNorm_nonneg hA _) hf
  exact (pairNorm_tsum_le hA hs).trans
    (Real.tsum_le_of_sum_le (fun k => pairNorm_nonneg hA _) hf)

end PairNorm

/-! ### 2. Weights of monomials and families -/

/-- Product of a function over the letters of a monomial. -/
def mprod {Λ : Type} (f : Λ → ℝ) (l : List Λ) : ℝ := (l.map f).prod

section Mprod

variable {Λ : Type}

@[simp] lemma mprod_nil (f : Λ → ℝ) : mprod f [] = 1 := rfl

@[simp] lemma mprod_cons (f : Λ → ℝ) (x : Λ) (l : List Λ) : mprod f (x :: l) = f x * mprod f l := by
  simp [mprod]

lemma mprod_append (f : Λ → ℝ) (l l' : List Λ) : mprod f (l ++ l') = mprod f l * mprod f l' := by
  simp [mprod]

lemma mprod_nonneg {f : Λ → ℝ} (hf : ∀ x, 0 ≤ f x) (l : List Λ) : 0 ≤ mprod f l := by
  induction l with
  | nil => simp
  | cons x l ih => rw [mprod_cons]; exact mul_nonneg (hf x) ih

lemma one_le_mprod {f : Λ → ℝ} (hf : ∀ x, 1 ≤ f x) (l : List Λ) : 1 ≤ mprod f l := by
  induction l with
  | nil => simp
  | cons x l ih => rw [mprod_cons]; exact one_le_mul_of_one_le_of_one_le (hf x) ih

lemma mprod_le_mprod {f g : Λ → ℝ} (hf : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ g x) (l : List Λ) :
    mprod f l ≤ mprod g l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [mprod_cons, mprod_cons]
    exact mul_le_mul (hfg x) ih (mprod_nonneg hf l) ((hf x).trans (hfg x))

lemma mprod_smul (s : ℝ) (f : Λ → ℝ) (l : List Λ) :
    mprod (fun x => s * f x) l = s ^ l.length * mprod f l := by
  induction l with
  | nil => simp
  | cons x l ih => rw [mprod_cons, mprod_cons, ih, List.length_cons, pow_succ]; ring

lemma mprod_const (s : ℝ) (l : List Λ) : mprod (fun _ : Λ => s) l = s ^ l.length := by
  simp [mprod]

lemma abs_mprod (f : Λ → ℝ) (l : List Λ) : |mprod f l| = mprod (fun x => |f x|) l := by
  induction l with
  | nil => simp
  | cons x l ih => rw [mprod_cons, mprod_cons, abs_mul, ih]

/-- A field that is at most `s` times the weight evaluates a monomial to at most `s ^ n` times its
weight. -/
lemma abs_mprod_le {ζ w : Λ → ℝ} {s : ℝ} (h : ∀ x, |ζ x| ≤ s * w x) (l : List Λ) :
    |mprod ζ l| ≤ s ^ l.length * mprod w l := by
  rw [abs_mprod, ← mprod_smul]
  exact mprod_le_mprod (fun _ => abs_nonneg _) h l

lemma mprod_map {Λ' : Type} (f : Λ' → ℝ) (θ : Λ → Λ') (l : List Λ) :
    mprod f (l.map θ) = mprod (fun x => f (θ x)) l := by
  simp [mprod, Function.comp_def]

end Mprod

lemma tsum_unit_pair (f : Unit → RPair) : ∑' i, f i = f () := by
  simp [tsum_fintype]

lemma sum_unit_le (S : Finset Unit) {c : ℝ} (hc : 0 ≤ c) : ∑ _i ∈ S, c ≤ c :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => hc).trans
    (by simp)

/-- A sum over a union of index types is at most the sum of the bounds of its parts. -/
lemma sum_sigma_le_of_le {κ : Type} {ι : κ → Type} {f : (Σ k, ι k) → ℝ} (hf : ∀ p, 0 ≤ f p)
    {b : κ → ℝ} {B : ℝ} (h : ∀ k (S : Finset (ι k)), ∑ i ∈ S, f ⟨k, i⟩ ≤ b k)
    (hb : ∀ S : Finset κ, ∑ k ∈ S, b k ≤ B) (S : Finset (Σ k, ι k)) : ∑ p ∈ S, f p ≤ B := by
  classical
  have hsub : S ⊆ (S.image Sigma.fst).sigma fun k =>
      S.preimage (Sigma.mk k) sigma_mk_injective.injOn := fun p hp => by
    rw [Finset.mem_sigma]
    exact ⟨Finset.mem_image_of_mem _ hp, by simpa using hp⟩
  calc ∑ p ∈ S, f p
      ≤ ∑ p ∈ (S.image Sigma.fst).sigma fun k =>
          S.preimage (Sigma.mk k) sigma_mk_injective.injOn, f p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hf p
    _ = ∑ k ∈ S.image Sigma.fst, ∑ i ∈ S.preimage (Sigma.mk k) sigma_mk_injective.injOn,
          f ⟨k, i⟩ := Finset.sum_sigma _ _ _
    _ ≤ ∑ k ∈ S.image Sigma.fst, b k := Finset.sum_le_sum fun k _ => h k _
    _ ≤ B := hb _

/-- A sum of products over pairs is at most the product of the bounds. -/
lemma sum_prod_le_of_le {ι ι' : Type} {f : ι → ℝ} {g : ι' → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hg : ∀ i, 0 ≤ g i) {b b' : ℝ} (h : ∀ S : Finset ι, ∑ i ∈ S, f i ≤ b)
    (h' : ∀ S : Finset ι', ∑ i ∈ S, g i ≤ b') (S : Finset (ι × ι')) :
    ∑ p ∈ S, f p.1 * g p.2 ≤ b * b' := by
  classical
  calc ∑ p ∈ S, f p.1 * g p.2
      ≤ ∑ p ∈ S.image Prod.fst ×ˢ S.image Prod.snd, f p.1 * g p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_product fun p _ _ =>
          mul_nonneg (hf _) (hg _)
    _ = (∑ i ∈ S.image Prod.fst, f i) * ∑ j ∈ S.image Prod.snd, g j := by
        rw [Finset.sum_mul_sum, Finset.sum_product]
    _ ≤ b * b' := mul_le_mul (h _) (h' _) (Finset.sum_nonneg fun j _ => hg j)
        (by simpa using h ∅)

/-- A family of monomials in the letters `Λ` with coefficients in pairs of numbers. -/
structure Fam (Λ : Type) where
  ι : Type
  a : ι → RPair
  m : ι → List Λ

namespace Fam

variable {Λ : Type} {A B B' : ℝ} {w : Λ → ℝ}

/-- One term of the polynomial. -/
def term (P : Fam Λ) (ζ : Λ → ℝ) (i : P.ι) : RPair := mprod ζ (P.m i) • P.a i

/-- The polynomial at the field `ζ`. -/
noncomputable def ev (P : Fam Λ) (ζ : Λ → ℝ) : RPair := ∑' i, P.term ζ i

/-- The sum of the coefficients, weighted by the letters, is at most `B`. -/
def NormLe (P : Fam Λ) (A : ℝ) (w : Λ → ℝ) (B : ℝ) : Prop :=
  ∀ S : Finset P.ι, ∑ i ∈ S, pairNorm A (P.a i) * mprod w (P.m i) ≤ B

/-- All monomials have degree `n`. -/
def Homog (P : Fam Λ) (n : ℕ) : Prop := ∀ i, (P.m i).length = n

lemma NormLe.nonneg {P : Fam Λ} (h : P.NormLe A w B) : 0 ≤ B := by simpa using h ∅

lemma NormLe.mono {P : Fam Λ} (h : P.NormLe A w B) (hB : B ≤ B') : P.NormLe A w B' :=
  fun S => (h S).trans hB

lemma NormLe.summable {P : Fam Λ} (hA : 0 ≤ A) (hw : ∀ x, 0 ≤ w x) (h : P.NormLe A w B) :
    Summable fun i => pairNorm A (P.a i) * mprod w (P.m i) :=
  summable_of_sum_le (fun i => mul_nonneg (pairNorm_nonneg hA _) (mprod_nonneg hw _)) h

lemma pairNorm_term_le {P : Fam Λ} (hA : 0 ≤ A) {ζ : Λ → ℝ} {s : ℝ}
    (hζ : ∀ x, |ζ x| ≤ s * w x) (i : P.ι) :
    pairNorm A (P.term ζ i) ≤ s ^ (P.m i).length * (pairNorm A (P.a i) * mprod w (P.m i)) := by
  unfold term
  rw [pairNorm_smul]
  calc |mprod ζ (P.m i)| * pairNorm A (P.a i)
      ≤ (s ^ (P.m i).length * mprod w (P.m i)) * pairNorm A (P.a i) :=
        mul_le_mul_of_nonneg_right (abs_mprod_le hζ _) (pairNorm_nonneg hA _)
    _ = _ := by ring

/-- For a homogeneous family the terms are absolutely summable at every field below the weight. -/
lemma NormLe.summable_term {P : Fam Λ} {n : ℕ} (hA : 0 ≤ A) (hw : ∀ x, 0 ≤ w x)
    (h : P.NormLe A w B) (hn : P.Homog n) {ζ : Λ → ℝ} {s : ℝ} (hζ : ∀ x, |ζ x| ≤ s * w x) :
    Summable fun i => pairNorm A (P.term ζ i) :=
  Summable.of_nonneg_of_le (fun i => pairNorm_nonneg hA _)
    (fun i => by simpa [hn i] using pairNorm_term_le hA hζ i) ((h.summable hA hw).mul_left (s ^ n))

lemma NormLe.summable_ev {P : Fam Λ} {n : ℕ} (hA : 0 ≤ A) (hw : ∀ x, 0 ≤ w x)
    (h : P.NormLe A w B) (hn : P.Homog n) {ζ : Λ → ℝ} {s : ℝ} (hζ : ∀ x, |ζ x| ≤ s * w x) :
    Summable (P.term ζ) :=
  summable_of_pairNorm hA (h.summable_term hA hw hn hζ)

/-- Size of a homogeneous polynomial at a field below `s` times the weight. -/
lemma NormLe.pairNorm_ev_le {P : Fam Λ} {n : ℕ} (hA : 0 ≤ A) (hw : ∀ x, 0 ≤ w x)
    (h : P.NormLe A w B) (hn : P.Homog n) {ζ : Λ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hζ : ∀ x, |ζ x| ≤ s * w x) : pairNorm A (P.ev ζ) ≤ B * s ^ n := by
  refine pairNorm_tsum_le_of_sum_le hA fun S => ?_
  calc ∑ i ∈ S, pairNorm A (P.term ζ i)
      ≤ ∑ i ∈ S, s ^ n * (pairNorm A (P.a i) * mprod w (P.m i)) :=
        Finset.sum_le_sum fun i _ => by simpa [hn i] using pairNorm_term_le hA hζ i
    _ = s ^ n * ∑ i ∈ S, pairNorm A (P.a i) * mprod w (P.m i) := by rw [Finset.mul_sum]
    _ ≤ s ^ n * B := mul_le_mul_of_nonneg_left (h S) (pow_nonneg hs n)
    _ = B * s ^ n := mul_comm _ _

lemma NormLe.norm_ev_le {P : Fam Λ} {n : ℕ} (hA : 0 ≤ A) (hw : ∀ x, 0 ≤ w x)
    (h : P.NormLe A w B) (hn : P.Homog n) {ζ : Λ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hζ : ∀ x, |ζ x| ≤ s * w x) : ‖P.ev ζ‖ ≤ B * s ^ n :=
  (norm_le_pairNorm hA _).trans (h.pairNorm_ev_le hA hw hn hs hζ)

/-! ### 3. Operations on families -/

/-- The empty family. -/
def zero : Fam Λ := ⟨Empty, Empty.elim, Empty.elim⟩

/-- A constant. -/
def const (c : RPair) : Fam Λ := ⟨Unit, fun _ => c, fun _ => []⟩

/-- One letter. -/
def leg (x : Λ) : Fam Λ := ⟨Unit, fun _ => 1, fun _ => [x]⟩

/-- Product with a coefficient. -/
def smul (c : RPair) (P : Fam Λ) : Fam Λ := ⟨P.ι, fun i => c * P.a i, P.m⟩

/-- Union of the families `P k`, `k : κ`. -/
def sigma {κ : Type} (P : κ → Fam Λ) : Fam Λ :=
  ⟨Σ k, (P k).ι, fun p => (P p.1).a p.2, fun p => (P p.1).m p.2⟩

/-- Product of two families. -/
def mul (P Q : Fam Λ) : Fam Λ :=
  ⟨P.ι × Q.ι, fun p => P.a p.1 * Q.a p.2, fun p => P.m p.1 ++ Q.m p.2⟩

@[simp] lemma zero_ev (ζ : Λ → ℝ) : (zero : Fam Λ).ev ζ = 0 := by
  unfold ev; exact @tsum_empty _ Empty _ _ _ _ _

lemma zero_normLe (hB : 0 ≤ B) : (zero : Fam Λ).NormLe A w B := fun S => by
  have : S = ∅ := Finset.eq_empty_of_isEmpty (α := Empty) S
  rw [this]; simpa using hB

lemma zero_homog (n : ℕ) : (zero : Fam Λ).Homog n := fun i => i.elim

@[simp] lemma const_ev (c : RPair) (ζ : Λ → ℝ) : (const c : Fam Λ).ev ζ = c := by
  refine (tsum_unit_pair fun i => (const c : Fam Λ).term ζ i).trans ?_
  simp [term, const]

lemma const_normLe (hA : 0 ≤ A) {c : RPair} (hc : pairNorm A c ≤ B) :
    (const c : Fam Λ).NormLe A w B := fun S =>
  (sum_unit_le S (c := pairNorm A c * mprod w ([] : List Λ))
    (by simpa using pairNorm_nonneg hA c)).trans (by simpa using hc)

lemma const_homog (c : RPair) : (const c : Fam Λ).Homog 0 := fun _ => rfl

@[simp] lemma leg_ev (x : Λ) (ζ : Λ → ℝ) : (leg x).ev ζ = (ζ x, ζ x) := by
  refine (tsum_unit_pair fun i => (leg x).term ζ i).trans ?_
  ext <;> simp [term, leg]

lemma leg_normLe (hw : ∀ x, 0 ≤ w x) {x : Λ} (hx : w x ≤ B) : (leg x).NormLe A w B := fun S =>
  (sum_unit_le S (c := pairNorm A (1 : RPair) * mprod w [x])
    (by simpa [pairNorm_one] using hw x)).trans (by simpa [pairNorm_one] using hx)

lemma leg_homog (x : Λ) : (leg x).Homog 1 := fun _ => rfl

lemma smul_ev (c : RPair) (P : Fam Λ) (ζ : Λ → ℝ) (hs : Summable (P.term ζ)) :
    (P.smul c).ev ζ = c * P.ev ζ := by
  unfold ev
  rw [← hs.tsum_mul_left c]
  exact tsum_congr fun i => by simp [term, smul]

lemma smul_normLe (hA : 0 ≤ A) (hw : ∀ x, 0 ≤ w x) {c : RPair} {b : ℝ} (hc : pairNorm A c ≤ b)
    {P : Fam Λ} (h : P.NormLe A w B) : (P.smul c).NormLe A w (b * B) := fun S => by
  have hb : 0 ≤ b := (pairNorm_nonneg hA c).trans hc
  calc ∑ i ∈ S, pairNorm A (c * P.a i) * mprod w (P.m i)
      ≤ ∑ i ∈ S, b * (pairNorm A (P.a i) * mprod w (P.m i)) := Finset.sum_le_sum fun i _ => by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((pairNorm_mul_le hA _ _).trans
          (mul_le_mul_of_nonneg_right hc (pairNorm_nonneg hA _))) (mprod_nonneg hw _)
    _ = b * ∑ i ∈ S, pairNorm A (P.a i) * mprod w (P.m i) := by rw [Finset.mul_sum]
    _ ≤ b * B := mul_le_mul_of_nonneg_left (h S) hb

lemma smul_homog {c : RPair} {P : Fam Λ} {n : ℕ} (h : P.Homog n) : (P.smul c).Homog n := h

/-- A union of families whose bounds are summable. -/
lemma sigma_normLe {κ : Type} {P : κ → Fam Λ} (hA : 0 ≤ A) (hw : ∀ x, 0 ≤ w x) {b : κ → ℝ}
    (h : ∀ k, (P k).NormLe A w (b k)) (hb : ∀ S : Finset κ, ∑ k ∈ S, b k ≤ B) :
    (sigma P).NormLe A w B := fun S =>
  sum_sigma_le_of_le (f := fun p : Σ k, (P k).ι => pairNorm A ((P p.1).a p.2) * mprod w ((P p.1).m p.2))
    (fun p => mul_nonneg (pairNorm_nonneg hA _) (mprod_nonneg hw _)) (fun k S => h k S) hb S

lemma sigma_homog {κ : Type} {P : κ → Fam Λ} {n : ℕ} (h : ∀ k, (P k).Homog n) :
    (sigma P).Homog n := fun p => h p.1 p.2

lemma sigma_ev {κ : Type} (P : κ → Fam Λ) (ζ : Λ → ℝ) (hs : Summable ((sigma P).term ζ)) :
    (sigma P).ev ζ = ∑' k, (P k).ev ζ :=
  hs.tsum_sigma' fun k => hs.sigma_factor k

lemma mul_normLe (hA : 0 ≤ A) (hw : ∀ x, 0 ≤ w x) {P Q : Fam Λ} (hP : P.NormLe A w B)
    (hQ : Q.NormLe A w B') : (P.mul Q).NormLe A w (B * B') := fun S => by
  refine le_trans (Finset.sum_le_sum fun p _ => ?_) (sum_prod_le_of_le
    (f := fun i => pairNorm A (P.a i) * mprod w (P.m i))
    (g := fun j => pairNorm A (Q.a j) * mprod w (Q.m j))
    (fun i => mul_nonneg (pairNorm_nonneg hA _) (mprod_nonneg hw _))
    (fun j => mul_nonneg (pairNorm_nonneg hA _) (mprod_nonneg hw _)) hP hQ S)
  change pairNorm A (P.a p.1 * Q.a p.2) * mprod w (P.m p.1 ++ Q.m p.2) ≤ _
  rw [mprod_append]
  calc _ ≤ (pairNorm A (P.a p.1) * pairNorm A (Q.a p.2)) *
        (mprod w (P.m p.1) * mprod w (Q.m p.2)) :=
        mul_le_mul_of_nonneg_right (pairNorm_mul_le hA _ _)
          (mul_nonneg (mprod_nonneg hw _) (mprod_nonneg hw _))
    _ = _ := by ring

lemma mul_homog {P Q : Fam Λ} {n n' : ℕ} (hP : P.Homog n) (hQ : Q.Homog n') :
    (P.mul Q).Homog (n + n') := fun p => by
  change (P.m p.1 ++ Q.m p.2).length = _
  rw [List.length_append, hP, hQ]

lemma mul_ev {P Q : Fam Λ} {ζ : Λ → ℝ} (hP : Summable fun i => ‖P.term ζ i‖)
    (hQ : Summable fun i => ‖Q.term ζ i‖) : (P.mul Q).ev ζ = P.ev ζ * Q.ev ζ := by
  unfold ev
  rw [tsum_mul_tsum_of_summable_norm hP hQ]
  refine tsum_congr fun p => ?_
  change mprod ζ (P.m p.1 ++ Q.m p.2) • (P.a p.1 * Q.a p.2) =
    (mprod ζ (P.m p.1) • P.a p.1) * (mprod ζ (Q.m p.2) • Q.a p.2)
  rw [mprod_append, smul_mul_smul_comm]

/-- Change of the weight: `w' ≤ c w` costs `c ^ n` in degree `n`. -/
lemma NormLe.reweight {P : Fam Λ} {n : ℕ} (hA : 0 ≤ A) {w' : Λ → ℝ} (hw' : ∀ x, 0 ≤ w' x)
    {c : ℝ} (hc : 0 ≤ c) (hle : ∀ x, w' x ≤ c * w x) (hn : P.Homog n) (h : P.NormLe A w B) :
    P.NormLe A w' (c ^ n * B) := fun S => by
  calc ∑ i ∈ S, pairNorm A (P.a i) * mprod w' (P.m i)
      ≤ ∑ i ∈ S, c ^ n * (pairNorm A (P.a i) * mprod w (P.m i)) := Finset.sum_le_sum fun i _ => by
        have h1 := mprod_le_mprod hw' hle (P.m i)
        rw [mprod_smul, hn i] at h1
        calc _ ≤ pairNorm A (P.a i) * (c ^ n * mprod w (P.m i)) :=
              mul_le_mul_of_nonneg_left h1 (pairNorm_nonneg hA _)
          _ = _ := by ring
    _ = c ^ n * ∑ i ∈ S, pairNorm A (P.a i) * mprod w (P.m i) := by rw [Finset.mul_sum]
    _ ≤ c ^ n * B := mul_le_mul_of_nonneg_left (h S) (pow_nonneg hc n)

end Fam

end PCMMassGap
