-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionFourBase30B
import Mathlib

/-!
# Section 4: a small calculus of weighted `ℓ¹` bounds

`WBd w f B` says that `f` is summable against the weight `w`, with weighted sum at most `B`.
`HBd w ρ F A B` says this for a sequence of lists `F h`, with one bound `A` for all `h` and the bound
`B ρ_h` for the later differences `F h' - F h`. Both are stable under sums, products, the diagonal
embedding and summation against a kernel. The fresh quadratic list is built by these operations.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

/-- The list `f` has weighted `ℓ¹` size at most `B`. -/
def WBd {ι : Type*} (w f : ι → ℝ) (B : ℝ) : Prop :=
  Summable (fun i => |f i| * w i) ∧ ∑' i, |f i| * w i ≤ B

namespace WBd

variable {ι κ : Type*} {w f g : ι → ℝ} {A B : ℝ}

lemma nonneg (hw : ∀ i, 0 ≤ w i) (hf : WBd w f A) : 0 ≤ A :=
  (tsum_nonneg fun i => mul_nonneg (abs_nonneg _) (hw i)).trans hf.2

lemma mono (hf : WBd w f A) (hAB : A ≤ B) : WBd w f B := ⟨hf.1, hf.2.trans hAB⟩

/-- Domination by another list, with another weight. -/
lemma of_le {w' : ι → ℝ} (hw' : ∀ i, 0 ≤ w' i) {c : ℝ} (hf : WBd w f A) (hc : 0 ≤ c)
    (hle : ∀ i, |g i| * w' i ≤ c * (|f i| * w i)) : WBd w' g (c * A) := by
  have hs : Summable (fun i => |g i| * w' i) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (abs_nonneg _) (hw' i)) hle (hf.1.mul_left c)
  refine ⟨hs, (hs.tsum_le_tsum hle (hf.1.mul_left c)).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hf.2 hc

lemma add (hw : ∀ i, 0 ≤ w i) (hf : WBd w f A) (hg : WBd w g B) :
    WBd w (fun i => f i + g i) (A + B) := by
  have hle : ∀ i, |f i + g i| * w i ≤ |f i| * w i + |g i| * w i := fun i => by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (hw i)
  have hs := Summable.of_nonneg_of_le (fun i => mul_nonneg (abs_nonneg _) (hw i)) hle (hf.1.add hg.1)
  refine ⟨hs, (hs.tsum_le_tsum hle (hf.1.add hg.1)).trans ?_⟩
  rw [hf.1.tsum_add hg.1]
  exact add_le_add hf.2 hg.2

lemma smul (c : ℝ) (hf : WBd w f A) : WBd w (fun i => c * f i) (|c| * A) := by
  have he : (fun i => |c * f i| * w i) = fun i => |c| * (|f i| * w i) := by
    funext i; rw [abs_mul, mul_assoc]
  refine ⟨by rw [he]; exact hf.1.mul_left _, ?_⟩
  rw [he, tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hf.2 (abs_nonneg c)

lemma congr (hf : WBd w f A) (h : ∀ i, f i = g i) : WBd w g A := by
  have : f = g := funext h
  rwa [← this]

/-- The tensor product of two lists. -/
lemma tensor {w' : κ → ℝ} {g : κ → ℝ} (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i)
    (hf : WBd w f A) (hg : WBd w' g B) :
    WBd (fun p : ι × κ => w p.1 * w' p.2) (fun p => f p.1 * g p.2) (A * B) := by
  have he : (fun p : ι × κ => |f p.1 * g p.2| * (w p.1 * w' p.2)) =
      fun p => (|f p.1| * w p.1) * (|g p.2| * w' p.2) := by
    funext p; rw [abs_mul]; ring
  have hs : Summable (fun p : ι × κ => (|f p.1| * w p.1) * (|g p.2| * w' p.2)) :=
    hf.1.mul_of_nonneg hg.1 (fun i => mul_nonneg (abs_nonneg _) (hw i))
      (fun i => mul_nonneg (abs_nonneg _) (hw' i))
  refine ⟨by rw [he]; exact hs, ?_⟩
  have hval := hf.1.tsum_mul_tsum hg.1 hs
  rw [he, ← hval]
  exact mul_le_mul hf.2 hg.2 (tsum_nonneg fun i => mul_nonneg (abs_nonneg _) (hw' i)) (hf.nonneg hw)

/-- The diagonal embedding of a list. -/
lemma diag [DecidableEq ι] (hf : WBd (fun i => w i * w i) f A) :
    WBd (fun p : ι × ι => w p.1 * w p.2) (fun p => if p.1 = p.2 then f p.1 else 0) A := by
  let dg : ι → ι × ι := fun u => (u, u)
  have hinj : Function.Injective dg := fun _ _ h => congrArg Prod.fst h
  let G : ι × ι → ℝ := fun p => |if p.1 = p.2 then f p.1 else 0| * (w p.1 * w p.2)
  have hsupp : ∀ p : ι × ι, p ∉ Set.range dg → G p = 0 := by
    rintro ⟨a, b⟩ hnot
    have hne : a ≠ b := fun hab => hnot ⟨a, by simp [dg, hab]⟩
    simp [G, hne]
  have hcomp : (G ∘ dg) = fun i => |f i| * (w i * w i) := by
    funext i; simp [G, dg]
  have hs : Summable G := (hinj.summable_iff hsupp).mp (by rw [hcomp]; exact hf.1)
  refine ⟨hs, ?_⟩
  have hsub : Function.support G ⊆ Set.range dg := by
    intro p hp; by_contra hnot; exact hp (hsupp p hnot)
  change ∑' p, G p ≤ A
  rw [← hinj.tsum_eq hsub]
  have : (∑' c, G (dg c)) = ∑' i, |f i| * (w i * w i) := tsum_congr fun i => congrFun hcomp i
  rw [this]; exact hf.2

lemma summable_abs (hw1 : ∀ i, 1 ≤ w i) (hf : WBd w f A) : Summable (fun i => |f i|) :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun i => le_mul_of_one_le_right (abs_nonneg _) (hw1 i)) hf.1

lemma summable_abs_of_pos (hw1 : ∀ i, 1 ≤ w i) (hf : WBd w f A) : ∑' i, |f i| ≤ A :=
  ((hf.summable_abs hw1).tsum_le_tsum
    (fun i => le_mul_of_one_le_right (abs_nonneg _) (hw1 i)) hf.1).trans hf.2

lemma zero : WBd w (fun _ => 0) 0 := by
  constructor <;> simp

lemma sum (hw : ∀ i, 0 ≤ w i) (S : Finset κ) {F : κ → ι → ℝ} {b : κ → ℝ}
    (hF : ∀ k ∈ S, WBd w (F k) (b k)) :
    WBd w (fun i => ∑ k ∈ S, F k i) (∑ k ∈ S, b k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zero (w := w)
  | insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self _ _)).add hw
      (ih fun k hk => hF k (Finset.mem_insert_of_mem hk))

/-- An infinite sum of lists. -/
lemma tsum (hw : ∀ i, 0 < w i) {F : κ → ι → ℝ} {b : κ → ℝ} (hF : ∀ k, WBd w (F k) (b k))
    (hb : Summable b) : WBd w (fun i => ∑' k, F k i) (∑' k, b k) := by
  have hnn : ∀ (k : κ) (i : ι), 0 ≤ |F k i| * w i := fun k i => mul_nonneg (abs_nonneg _) (hw i).le
  have hprod : Summable (fun p : κ × ι => |F p.1 p.2| * w p.2) :=
    (summable_prod_of_nonneg fun p => hnn p.1 p.2).mpr ⟨fun k => (hF k).1,
      Summable.of_nonneg_of_le (fun k => tsum_nonneg (hnn k)) (fun k => (hF k).2) hb⟩
  have hswap : Summable (fun p : ι × κ => |F p.2 p.1| * w p.1) := hprod.prod_symm
  have hmarg := (summable_prod_of_nonneg fun p : ι × κ => hnn p.2 p.1).mp hswap
  have hle : ∀ i, |∑' k, F k i| * w i ≤ ∑' k, |F k i| * w i := fun i => by
    rw [tsum_mul_right]
    refine mul_le_mul_of_nonneg_right ?_ (hw i).le
    have hsi : Summable (fun k => ‖F k i‖) := by
      refine ((hmarg.1 i).mul_right (w i)⁻¹).congr fun k => ?_
      rw [Real.norm_eq_abs]; exact mul_inv_cancel_right₀ (hw i).ne' _
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsi
  have hs := Summable.of_nonneg_of_le (fun i => mul_nonneg (abs_nonneg _) (hw i).le) hle hmarg.2
  refine ⟨hs, (hs.tsum_le_tsum hle hmarg.2).trans ?_⟩
  have hcomm : (∑' i, ∑' k, |F k i| * w i) = ∑' k, ∑' i, |F k i| * w i :=
    Summable.tsum_comm' (f := fun k i => |F k i| * w i) hprod (fun k => (hF k).1) (fun i => hmarg.1 i)
  rw [hcomm]
  exact (Summable.of_nonneg_of_le (fun k => tsum_nonneg (hnn k)) (fun k => (hF k).2) hb).tsum_le_tsum
    (fun k => (hF k).2) hb

end WBd

/-- A bounded sequence of numbers with later differences bounded by `B ρ_h`. -/
def HSc (ρ : ℕ → ℝ) (a : ℕ → ℝ) (A B : ℝ) : Prop :=
  (∀ h, |a h| ≤ A) ∧ ∀ h h', h ≤ h' → |a h' - a h| ≤ B * ρ h

/-- A sequence of lists with uniform weighted size `A` and later differences of size `B ρ_h`. -/
def HBd {ι : Type*} (w : ι → ℝ) (ρ : ℕ → ℝ) (F : ℕ → ι → ℝ) (A B : ℝ) : Prop :=
  (∀ h, WBd w (F h) A) ∧ ∀ h h', h ≤ h' → WBd w (fun i => F h' i - F h i) (B * ρ h)

namespace HSc

variable {ρ : ℕ → ℝ} {a b : ℕ → ℝ} {A B A' B' : ℝ}

lemma nonneg (ha : HSc ρ a A B) : 0 ≤ A := (abs_nonneg _).trans (ha.1 0)

lemma const (c : ℝ) : HSc ρ (fun _ => c) |c| 0 := ⟨fun _ => le_rfl, fun _ _ _ => by simp⟩

lemma add (ha : HSc ρ a A B) (hb : HSc ρ b A' B') :
    HSc ρ (fun h => a h + b h) (A + A') (B + B') := by
  refine ⟨fun h => (abs_add_le _ _).trans (add_le_add (ha.1 h) (hb.1 h)), fun h h' hh => ?_⟩
  have e : a h' + b h' - (a h + b h) = (a h' - a h) + (b h' - b h) := by ring
  rw [e, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (ha.2 h h' hh) (hb.2 h h' hh))

lemma mul (ha : HSc ρ a A B) (hb : HSc ρ b A' B') :
    HSc ρ (fun h => a h * b h) (A * A') (B * A' + A * B') := by
  refine ⟨fun h => ?_, fun h h' hh => ?_⟩
  · rw [abs_mul]; exact mul_le_mul (ha.1 h) (hb.1 h) (abs_nonneg _) ha.nonneg
  · have e : a h' * b h' - a h * b h = (a h' - a h) * b h' + a h * (b h' - b h) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul (ha.2 h h' hh) (hb.1 h') (abs_nonneg _) ((abs_nonneg _).trans (ha.2 h h' hh))
    have h2 := mul_le_mul (ha.1 h) (hb.2 h h' hh) (abs_nonneg _) ha.nonneg
    calc _ ≤ _ := add_le_add h1 h2
      _ = _ := by ring

lemma smul (c : ℝ) (ha : HSc ρ a A B) : HSc ρ (fun h => c * a h) (|c| * A) (|c| * B) := by
  have h := (const (ρ := ρ) c).mul ha
  simpa using h

lemma sub (ha : HSc ρ a A B) (hb : HSc ρ b A' B') :
    HSc ρ (fun h => a h - b h) (A + A') (B + B') := by
  have h := ha.add (hb.smul (-1))
  simpa [sub_eq_add_neg] using h

lemma sum {κ : Type*} (S : Finset κ) {F : κ → ℕ → ℝ} {c d : κ → ℝ}
    (hF : ∀ k ∈ S, HSc ρ (F k) (c k) (d k)) :
    HSc ρ (fun h => ∑ k ∈ S, F k h) (∑ k ∈ S, c k) (∑ k ∈ S, d k) := by
  refine ⟨fun h => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => (hF k hk).1 h),
    fun h h' hh => ?_⟩
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => (hF k hk).2 h h' hh)

end HSc

namespace HBd

variable {ι κ : Type*} {w : ι → ℝ} {ρ : ℕ → ℝ} {F G : ℕ → ι → ℝ} {A B A' B' : ℝ}

lemma mono (hρ : ∀ h, 0 ≤ ρ h) (hF : HBd w ρ F A B) (hA : A ≤ A') (hB : B ≤ B') :
    HBd w ρ F A' B' :=
  ⟨fun h => (hF.1 h).mono hA, fun h h' hh => (hF.2 h h' hh).mono (mul_le_mul_of_nonneg_right hB (hρ h))⟩

lemma add (hw : ∀ i, 0 ≤ w i) (hF : HBd w ρ F A B) (hG : HBd w ρ G A' B') :
    HBd w ρ (fun h i => F h i + G h i) (A + A') (B + B') := by
  refine ⟨fun h => (hF.1 h).add hw (hG.1 h), fun h h' hh => ?_⟩
  rw [add_mul]
  exact ((hF.2 h h' hh).add hw (hG.2 h h' hh)).congr fun i => by ring

/-- Multiplication by a sequence of numbers. -/
lemma scalar (hw : ∀ i, 0 ≤ w i) {a : ℕ → ℝ} (ha : HSc ρ a A' B') (hF : HBd w ρ F A B) :
    HBd w ρ (fun h i => a h * F h i) (A' * A) (B' * A + A' * B) := by
  refine ⟨fun h => ((hF.1 h).smul (a h)).mono
    (mul_le_mul_of_nonneg_right (ha.1 h) ((hF.1 h).nonneg hw)), fun h h' hh => ?_⟩
  have h1 := ((hF.1 h').smul (a h' - a h)).mono
    (mul_le_mul_of_nonneg_right (ha.2 h h' hh) ((hF.1 h').nonneg hw))
  have h2 := ((hF.2 h h' hh).smul (a h)).mono
    (mul_le_mul_of_nonneg_right (ha.1 h) ((hF.2 h h' hh).nonneg hw))
  exact ((h1.add hw h2).congr fun i => by ring).mono (le_of_eq (by ring))

lemma smul (hw : ∀ i, 0 ≤ w i) (c : ℝ) (hF : HBd w ρ F A B) :
    HBd w ρ (fun h i => c * F h i) (|c| * A) (|c| * B) := by
  have h := hF.scalar hw (HSc.const c)
  simpa using h

lemma sub (hw : ∀ i, 0 ≤ w i) (hF : HBd w ρ F A B) (hG : HBd w ρ G A' B') :
    HBd w ρ (fun h i => F h i - G h i) (A + A') (B + B') := by
  have h := hF.add hw (hG.smul hw (-1))
  simpa [sub_eq_add_neg] using h

lemma sum (hw : ∀ i, 0 ≤ w i) (S : Finset κ) {F : κ → ℕ → ι → ℝ} {c d : κ → ℝ}
    (hF : ∀ k ∈ S, HBd w ρ (F k) (c k) (d k)) :
    HBd w ρ (fun h i => ∑ k ∈ S, F k h i) (∑ k ∈ S, c k) (∑ k ∈ S, d k) := by
  refine ⟨fun h => WBd.sum hw S fun k hk => (hF k hk).1 h, fun h h' hh => ?_⟩
  rw [Finset.sum_mul]
  exact (WBd.sum hw S fun k hk => (hF k hk).2 h h' hh).congr fun i => by
    rw [Finset.sum_sub_distrib]

lemma tensor {w' : κ → ℝ} {G : ℕ → κ → ℝ} (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i)
    (hF : HBd w ρ F A B) (hG : HBd w' ρ G A' B') :
    HBd (fun p : ι × κ => w p.1 * w' p.2) ρ (fun h p => F h p.1 * G h p.2)
      (A * A') (B * A' + A * B') := by
  have hww : ∀ p : ι × κ, 0 ≤ w p.1 * w' p.2 := fun p => mul_nonneg (hw _) (hw' _)
  refine ⟨fun h => (hF.1 h).tensor hw hw' (hG.1 h), fun h h' hh => ?_⟩
  have h1 := (hF.2 h h' hh).tensor hw hw' (hG.1 h')
  have h2 := (hF.1 h).tensor hw hw' (hG.2 h h' hh)
  exact ((h1.add hww h2).congr fun p => by ring).mono (le_of_eq (by ring))

lemma diag [DecidableEq ι] (hF : HBd (fun i => w i * w i) ρ F A B) :
    HBd (fun p : ι × ι => w p.1 * w p.2) ρ (fun h p => if p.1 = p.2 then F h p.1 else 0) A B :=
  ⟨fun h => (hF.1 h).diag, fun h h' hh => (hF.2 h h' hh).diag.congr fun p => by
    by_cases hp : p.1 = p.2 <;> simp [hp]⟩

/-- Multiplication of a kernel row by a bounded kernel. -/
lemma mul_bdd (hw : ∀ i, 0 ≤ w i) (hF : HBd w ρ F A B) {c : ℕ → ι → ℝ}
    (hc : ∀ i, HSc ρ (fun h => c h i) A' B') (hA' : 0 ≤ A') (hB' : ∀ h, 0 ≤ B' * ρ h) :
    HBd w ρ (fun h i => F h i * c h i) (A' * A) (B' * A + A' * B) := by
  refine ⟨fun h => (hF.1 h).of_le hw hA' fun i => ?_, fun h h' hh => ?_⟩
  · rw [abs_mul]
    have := mul_le_mul_of_nonneg_left ((hc i).1 h) (mul_nonneg (abs_nonneg (F h i)) (hw i))
    calc _ = |F h i| * w i * |c h i| := by ring
      _ ≤ _ := this
      _ = _ := by ring
  · have hBρ : 0 ≤ B' * ρ h := hB' h
    have h1 : WBd w (fun i => F h' i * (c h' i - c h i)) (B' * ρ h * A) :=
      (hF.1 h').of_le hw hBρ fun i => by
        rw [abs_mul]
        have := mul_le_mul_of_nonneg_left ((hc i).2 h h' hh) (mul_nonneg (abs_nonneg (F h' i)) (hw i))
        calc _ = |F h' i| * w i * |c h' i - c h i| := by ring
          _ ≤ _ := this
          _ = _ := by ring
    have h2 : WBd w (fun i => (F h' i - F h i) * c h i) (A' * (B * ρ h)) :=
      (hF.2 h h' hh).of_le hw hA' fun i => by
        rw [abs_mul]
        have := mul_le_mul_of_nonneg_left ((hc i).1 h) (mul_nonneg (abs_nonneg (F h' i - F h i)) (hw i))
        calc _ = |F h' i - F h i| * w i * |c h i| := by ring
          _ ≤ _ := this
          _ = _ := by ring
    exact ((h1.add hw h2).congr fun i => by ring).mono (le_of_eq (by ring))

/-- Summation of a family of lists against a kernel row. The kernel weight `g` absorbs the growth of
the bounds of the family. -/
lemma ktsum {g : κ → ℝ} (hw : ∀ i, 0 < w i) {k : ℕ → κ → ℝ}
    (hk : HBd g ρ k A B) {F : ℕ → κ → ι → ℝ}
    (hF : ∀ j, HBd w ρ (fun h => F h j) (A' * g j) (B' * g j)) (hA' : 0 ≤ A') (hB' : ∀ h, 0 ≤ B' * ρ h) :
    HBd w ρ (fun h i => ∑' j, k h j * F h j i) (A' * A) (A' * B + B' * A) := by
  have hw0 : ∀ i, 0 ≤ w i := fun i => (hw i).le
  -- a sum of a kernel against lists, with bounds proportional to `g`
  have key : ∀ (c : κ → ℝ) (Φ : κ → ι → ℝ) (a b : ℝ), WBd g c a → 0 ≤ b →
      (∀ j, WBd w (Φ j) (b * g j)) →
      WBd w (fun i => ∑' j, c j * Φ j i) (b * a) ∧ ∀ i, Summable (fun j => c j * Φ j i) := by
    intro c Φ a b hc hb hΦ
    have hbd : ∀ j, WBd w (fun i => c j * Φ j i) (b * (|c j| * g j)) := fun j =>
      ((hΦ j).smul (c j)).mono (le_of_eq (by ring))
    refine ⟨(WBd.tsum hw hbd (hc.1.mul_left b)).mono ?_, fun i => ?_⟩
    · rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hc.2 hb
    · refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_)
        ((hc.1.mul_left b).mul_right (w i)⁻¹))
      have hnn : ∀ i, 0 ≤ |c j * Φ j i| * w i := fun i => mul_nonneg (abs_nonneg _) (hw0 i)
      have h1 := ((hbd j).1.le_tsum i fun i' _ => hnn i').trans (hbd j).2
      rw [← div_eq_mul_inv, le_div_iff₀ (hw i)]; exact h1
  refine ⟨fun h => (key (k h) (F h) A A' (hk.1 h) hA' fun j => (hF j).1 h).1, fun h h' hh => ?_⟩
  have h1 := key (fun j => k h' j - k h j) (F h') (B * ρ h) A' (hk.2 h h' hh) hA' fun j => (hF j).1 h'
  have h2 := key (k h) (fun j i => F h' j i - F h j i) A (B' * ρ h) (hk.1 h) (hB' h) fun j =>
    ((hF j).2 h h' hh).mono (le_of_eq (by ring))
  have h3 := key (k h') (F h') A A' (hk.1 h') hA' fun j => (hF j).1 h'
  have h4 := key (k h) (F h) A A' (hk.1 h) hA' fun j => (hF j).1 h
  refine ((h1.1.add hw0 h2.1).congr fun i => ?_).mono (le_of_eq (by ring))
  rw [← (h1.2 i).tsum_add (h2.2 i), ← (h3.2 i).tsum_sub (h4.2 i)]
  exact tsum_congr fun j => by ring

end HBd

/-- Summation of bounded sequences against a kernel row. -/
lemma HSc.ktsum {κ : Type*} {ρ : ℕ → ℝ} {k c : ℕ → κ → ℝ} {A B A' B' : ℝ}
    (hk : HBd (fun _ => 1) ρ k A B) (hc : ∀ j, HSc ρ (fun h => c h j) A' B') (hA' : 0 ≤ A')
    (hB' : ∀ h, 0 ≤ B' * ρ h) :
    HSc ρ (fun h => ∑' j, k h j * c h j) (A' * A) (A' * B + B' * A) := by
  have hu : ∀ (f : Unit → ℝ) (b : ℝ), WBd (fun _ : Unit => (1 : ℝ)) f b ↔ |f ()| ≤ b := fun f b => by
    constructor
    · intro hf; simpa using hf.2
    · intro hf; exact ⟨(hasSum_fintype _).summable, by simpa using hf⟩
  have h := HBd.ktsum (ι := Unit) (w := fun _ => 1) (F := fun h j _ => c h j)
    (fun _ => one_pos) hk (A' := A') (B' := B') (fun j => ⟨fun h => (hu _ _).mpr (by simpa using (hc j).1 h),
      fun h h' hh => (hu _ _).mpr (by simpa using (hc j).2 h h' hh)⟩) hA' hB'
  exact ⟨fun h' => (hu _ _).mp (h.1 h'), fun h₁ h₂ hh => (hu _ _).mp (h.2 h₁ h₂ hh)⟩

/-- Some uniform bound and some history bound hold. -/
def HGood {ι : Type*} (w : ι → ℝ) (ρ : ℕ → ℝ) (F : ℕ → ι → ℝ) : Prop := ∃ A B, HBd w ρ F A B

/-- Some uniform bound and some history bound hold, for numbers. -/
def SGood (ρ : ℕ → ℝ) (a : ℕ → ℝ) : Prop := ∃ A B, HSc ρ a A B

namespace SGood

variable {ρ a b : ℕ → ℝ}

lemma const (c : ℝ) : SGood ρ (fun _ => c) := ⟨_, _, HSc.const c⟩
lemma add : SGood ρ a → SGood ρ b → SGood ρ (fun h => a h + b h)
  | ⟨_, _, ha⟩, ⟨_, _, hb⟩ => ⟨_, _, ha.add hb⟩
lemma sub : SGood ρ a → SGood ρ b → SGood ρ (fun h => a h - b h)
  | ⟨_, _, ha⟩, ⟨_, _, hb⟩ => ⟨_, _, ha.sub hb⟩
lemma mul : SGood ρ a → SGood ρ b → SGood ρ (fun h => a h * b h)
  | ⟨_, _, ha⟩, ⟨_, _, hb⟩ => ⟨_, _, ha.mul hb⟩
lemma smul (c : ℝ) : SGood ρ a → SGood ρ (fun h => c * a h)
  | ⟨_, _, ha⟩ => ⟨_, _, ha.smul c⟩
lemma sum {κ : Type*} (S : Finset κ) {F : κ → ℕ → ℝ} (hF : ∀ k ∈ S, SGood ρ (F k)) :
    SGood ρ (fun h => ∑ k ∈ S, F k h) := by
  classical
  choose! c d hcd using hF
  exact ⟨_, _, HSc.sum S hcd⟩

end SGood

namespace HGood

variable {ι κ : Type*} {w : ι → ℝ} {ρ : ℕ → ℝ} {F G : ℕ → ι → ℝ}

lemma add (hw : ∀ i, 0 ≤ w i) : HGood w ρ F → HGood w ρ G → HGood w ρ (fun h i => F h i + G h i)
  | ⟨_, _, hF⟩, ⟨_, _, hG⟩ => ⟨_, _, hF.add hw hG⟩
lemma sub (hw : ∀ i, 0 ≤ w i) : HGood w ρ F → HGood w ρ G → HGood w ρ (fun h i => F h i - G h i)
  | ⟨_, _, hF⟩, ⟨_, _, hG⟩ => ⟨_, _, hF.sub hw hG⟩
lemma smul (hw : ∀ i, 0 ≤ w i) (c : ℝ) : HGood w ρ F → HGood w ρ (fun h i => c * F h i)
  | ⟨_, _, hF⟩ => ⟨_, _, hF.smul hw c⟩
lemma scalar (hw : ∀ i, 0 ≤ w i) {a : ℕ → ℝ} : SGood ρ a → HGood w ρ F → HGood w ρ (fun h i => a h * F h i)
  | ⟨_, _, ha⟩, ⟨_, _, hF⟩ => ⟨_, _, hF.scalar hw ha⟩
lemma tensor {w' : κ → ℝ} {G : ℕ → κ → ℝ} (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i) :
    HGood w ρ F → HGood w' ρ G →
      HGood (fun p : ι × κ => w p.1 * w' p.2) ρ (fun h p => F h p.1 * G h p.2)
  | ⟨_, _, hF⟩, ⟨_, _, hG⟩ => ⟨_, _, hF.tensor hw hw' hG⟩
lemma sum (hw : ∀ i, 0 ≤ w i) (S : Finset κ) {F : κ → ℕ → ι → ℝ} (hF : ∀ k ∈ S, HGood w ρ (F k)) :
    HGood w ρ (fun h i => ∑ k ∈ S, F k h i) := by
  classical
  choose! c d hcd using hF
  exact ⟨_, _, HBd.sum hw S hcd⟩

end HGood

end PCMMassGap
