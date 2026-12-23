-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitCalc30B
public import Mathlib.Data.Fintype.Perm
import Mathlib

/-!
# Section 3, the canonical orbit: symmetric coefficients of a homogeneous family

`symCoef P x` is the symmetrized coefficient of the tuple `x` of letters. The family is the sum of `symCoef P x ∏ ζ (x j)`. The
symmetrized coefficients are signed sums of the values of the family (`polar_eq`). So they depend only on the values.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

lemma prod_le_pow_oc {n : ℕ} {g : Fin n → ℝ} {R : ℝ} (h0 : ∀ i, 0 ≤ g i) (h : ∀ i, g i ≤ R) : ∏ i, g i ≤ R ^ n := by
  calc ∏ i, g i ≤ ∏ _i : Fin n, R := by
        gcongr with i _
        · exact fun i _ => h0 i
        · exact h i
    _ = _ := by simp

lemma abs_prod_le_pow {n : ℕ} {f : Fin n → ℝ} {R : ℝ} (h : ∀ i, |f i| ≤ R) : |∏ i, f i| ≤ R ^ n := by
  rw [Finset.abs_prod]
  exact prod_le_pow_oc (fun i => abs_nonneg _) h

/-- Inclusion and exclusion: only permutations survive. -/
lemma sum_signed_maps {n : ℕ} (g : (Fin n → Fin n) → ℝ) :
    ∑ S : Finset (Fin n), (-1) ^ (n + S.card) * ∑ f ∈ Fintype.piFinset (fun _ : Fin n => S), g f =
      ∑ π : Equiv.Perm (Fin n), g π := by
  classical
  -- the sign sum over the sets that contain the image of a map
  have h1 : ∀ f : Fin n → Fin n, ∑ S : Finset (Fin n), (if ∀ i, f i ∈ S then (-1 : ℝ) ^ (n + S.card) else 0) =
      if Function.Bijective f then 1 else 0 := fun f => by
    have h2 := Finset.prod_add (fun _ : Fin n => (-1 : ℝ)) (fun j => if j ∈ Set.range f then (0 : ℝ) else 1) Finset.univ
    have h3 : ∀ S : Finset (Fin n), (∏ _j ∈ S, (-1 : ℝ)) * ∏ j ∈ Finset.univ \ S, (if j ∈ Set.range f then (0 : ℝ) else 1) =
        if ∀ i, f i ∈ S then (-1 : ℝ) ^ S.card else 0 := fun S => by
      rw [Finset.prod_const]
      split_ifs with hS
      · rw [Finset.prod_eq_one, mul_one]
        intro j hj
        rw [ite_eq_right]
        rintro ⟨i, rfl⟩
        exact (Finset.mem_sdiff.mp hj).2 (hS i)
      · push Not at hS
        obtain ⟨i, hi⟩ := hS
        rw [Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ (f i), hi⟩), mul_zero]
        rw [ite_eq_left (show f i ∈ Set.range f from ⟨i, rfl⟩)]
    simp only [Finset.powerset_univ, h3] at h2
    have h4 : ∑ S : Finset (Fin n), (if ∀ i, f i ∈ S then (-1 : ℝ) ^ (n + S.card) else 0) =
        (-1) ^ n * ∑ S : Finset (Fin n), if ∀ i, f i ∈ S then (-1 : ℝ) ^ S.card else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      split_ifs
      · rw [pow_add]
      · rw [mul_zero]
    rw [h4, ← h2]
    split_ifs with hb
    · have h5 : ∀ j, (-1 : ℝ) + (if j ∈ Set.range f then (0 : ℝ) else 1) = -1 := fun j => by
        rw [ite_eq_left (show j ∈ Set.range f from hb.2 j), add_zero]
      simp only [h5]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_add, ← two_mul, pow_mul]; simp
    · have hns : ¬Function.Surjective f := fun h => hb (Finite.surjective_iff_bijective.mp h)
      obtain ⟨j, hj⟩ : ∃ j, j ∉ Set.range f := by
        by_contra hall; push Not at hall; exact hns fun j => hall j
      rw [Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
      rw [ite_eq_right hj]; norm_num
  have h2 : ∀ S : Finset (Fin n), (-1 : ℝ) ^ (n + S.card) * ∑ f ∈ Fintype.piFinset (fun _ : Fin n => S), g f =
      ∑ f : Fin n → Fin n, (if ∀ i, f i ∈ S then (-1 : ℝ) ^ (n + S.card) else 0) * g f := fun S => by
    rw [Finset.mul_sum]
    have h3 : Fintype.piFinset (fun _ : Fin n => S) = Finset.univ.filter fun f : Fin n → Fin n => ∀ i, f i ∈ S := by
      ext f; simp
    rw [h3, Finset.sum_filter]
    exact Finset.sum_congr rfl fun f _ => by split_ifs <;> simp
  simp only [h2]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, h1]
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun π _ => (π : Fin n → Fin n))
    (fun π _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, π.bijective⟩)
    (fun π _ π' _ h => DFunLike.coe_injective h) (fun f hf => ?_) fun π _ => rfl
  exact ⟨Equiv.ofBijective f (Finset.mem_filter.mp hf).2, Finset.mem_univ _, rfl⟩

namespace Fam

variable {Λ : Type} {A B : ℝ} {w : Λ → ℝ} {n : ℕ}

/-- The letters of a monomial as a tuple. -/
def tup (P : Fam Λ) (hn : P.Homog n) (i : P.ι) (j : Fin n) : Λ := (P.m i).get (j.cast (hn i).symm)

lemma mprod_tup (P : Fam Λ) (hn : P.Homog n) (i : P.ι) (f : Λ → ℝ) : mprod f (P.m i) = ∏ j, f (P.tup hn i j) := by
  have h1 : ∀ l : List Λ, mprod f l = ∏ j : Fin l.length, f (l.get j) := fun l => by
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [mprod_cons, ih]
      exact (Fin.prod_univ_succ (n := l.length) fun j => f ((x :: l).get j)).symm
  rw [h1]
  exact (Fintype.prod_equiv (finCongr (hn i).symm) _ _ fun j => rfl).symm

/-- Coefficient of a tuple of letters. -/
noncomputable def rawCoef (P : Fam Λ) (hn : P.Homog n) (x : Fin n → Λ) : RPair :=
  ∑' i : P.tup hn ⁻¹' {x}, P.a i

/-- Symmetrized coefficient. -/
noncomputable def symCoef (P : Fam Λ) (hn : P.Homog n) (x : Fin n → Λ) : RPair :=
  ((n.factorial : ℝ)⁻¹) • ∑ π : Equiv.Perm (Fin n), P.rawCoef hn (x ∘ π)

lemma rawCoef_norm (hA : 0 ≤ A) (hw : ∀ x, 0 < w x) {P : Fam Λ} (hn : P.Homog n) (h : P.NormLe A w B)
    (S : Finset (Fin n → Λ)) : ∑ x ∈ S, pairNorm A (P.rawCoef hn x) * ∏ j, w (x j) ≤ B := by
  have hs := h.summable hA fun x => (hw x).le
  have hpos : ∀ x : Fin n → Λ, 0 < ∏ j, w (x j) := fun x => Finset.prod_pos fun j _ => hw _
  -- summation in the fibers
  have hterm : ∀ (x : Fin n → Λ), pairNorm A (P.rawCoef hn x) * ∏ j, w (x j) ≤
      ∑' i : P.tup hn ⁻¹' {x}, pairNorm A (P.a i) * mprod w (P.m i) := fun x => by
    have hsf : Summable fun i : P.tup hn ⁻¹' {x} => pairNorm A (P.a i) * mprod w (P.m i) := hs.subtype _
    have hval : ∀ i : P.tup hn ⁻¹' {x}, mprod w (P.m i) = ∏ j, w (x j) := fun i => by
      rw [P.mprod_tup hn]
      have : P.tup hn i.1 = x := i.2
      rw [this]
    simp only [hval] at hsf ⊢
    have hsf' : Summable fun i : P.tup hn ⁻¹' {x} => pairNorm A (P.a i) :=
      (summable_mul_right_iff (hpos x).ne').mp hsf
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (pairNorm_tsum_le hA hsf') (hpos x).le
  have hfib := hs.hasSum.tsum_fiberwise (P.tup hn)
  have hnn : ∀ x : Fin n → Λ, 0 ≤ ∑' i : P.tup hn ⁻¹' {x}, pairNorm A (P.a i) * mprod w (P.m i) := fun x =>
    tsum_nonneg fun i => mul_nonneg (pairNorm_nonneg hA _) (mprod_nonneg (fun x => (hw x).le) _)
  calc _ ≤ ∑ x ∈ S, ∑' i : P.tup hn ⁻¹' {x}, pairNorm A (P.a i) * mprod w (P.m i) :=
        Finset.sum_le_sum fun x _ => hterm x
    _ ≤ ∑' i, pairNorm A (P.a i) * mprod w (P.m i) := sum_le_hasSum S (fun x _ => hnn x) hfib
    _ ≤ B := Real.tsum_le_of_sum_le (fun i => mul_nonneg (pairNorm_nonneg hA _)
        (mprod_nonneg (fun x => (hw x).le) _)) h

/-- Bound of the symmetrized coefficients. -/
lemma symCoef_norm (hA : 0 ≤ A) (hw : ∀ x, 0 < w x) {P : Fam Λ} (hn : P.Homog n) (h : P.NormLe A w B)
    (S : Finset (Fin n → Λ)) : ∑ x ∈ S, pairNorm A (P.symCoef hn x) * ∏ j, w (x j) ≤ B := by
  classical
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hpos : ∀ x : Fin n → Λ, 0 < ∏ j, w (x j) := fun x => Finset.prod_pos fun j _ => hw _
  have h1 : ∀ x : Fin n → Λ, pairNorm A (P.symCoef hn x) * ∏ j, w (x j) ≤
      (n.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), pairNorm A (P.rawCoef hn (x ∘ π)) * ∏ j, w ((x ∘ π) j) := fun x => by
    unfold symCoef
    rw [pairNorm_smul, abs_of_pos (inv_pos.mpr hf), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hf).le
    have h2 : ∀ π : Equiv.Perm (Fin n), ∏ j, w ((x ∘ π) j) = ∏ j, w (x j) := fun π => Equiv.prod_comp π fun j => w (x j)
    simp only [h2]
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (pairNorm_sum_le hA _ _) (hpos x).le
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h2 : ∀ π : Equiv.Perm (Fin n), ∑ x ∈ S, pairNorm A (P.rawCoef hn (x ∘ π)) * ∏ j, w ((x ∘ π) j) ≤ B := fun π => by
    have hinj : Function.Injective fun x : Fin n → Λ => x ∘ π := fun x y hxy => by
      funext j; have := congrFun hxy (π.symm j); simpa using this
    have h3 := rawCoef_norm hA hw hn h (S.image fun x => x ∘ π)
    rwa [Finset.sum_image fun a _ b _ hab => hinj hab] at h3
  calc _ ≤ (n.factorial : ℝ)⁻¹ * ∑ _π : Equiv.Perm (Fin n), B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => h2 π) (inv_pos.mpr hf).le
    _ = B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hf.ne']

section Eval

variable {P : Fam Λ} (hn : P.Homog n) (hA : 0 ≤ A) (hw : ∀ x, 1 ≤ w x) (h : P.NormLe A w B)

include hA hw h in
lemma rawCoef_summable {c : (Fin n → Λ) → ℝ} {R : ℝ} (hc : ∀ x, |c x| ≤ R) :
    Summable fun x => c x • P.rawCoef hn x := by
  have h1 : Summable fun x => pairNorm A (P.rawCoef hn x) * ∏ j, w (x j) :=
    summable_of_sum_le (fun x => mul_nonneg (pairNorm_nonneg hA _)
      (Finset.prod_nonneg fun j _ => zero_le_one.trans (hw _)))
      (rawCoef_norm hA (fun x => zero_lt_one.trans_le (hw x)) hn h)
  refine Summable.of_norm_bounded (h1.mul_left |R|) fun x => ?_
  rw [norm_smul, Real.norm_eq_abs]
  have h2 : 1 ≤ ∏ j, w (x j) := by
    calc (1 : ℝ) = ∏ _j : Fin n, 1 := by simp
      _ ≤ _ := by gcongr with j _; exact hw _
  refine mul_le_mul ((hc x).trans (le_abs_self R)) ?_ (norm_nonneg _) (abs_nonneg R)
  exact (norm_le_pairNorm hA _).trans (le_mul_of_one_le_right (pairNorm_nonneg hA _) h2)

include hA hw h in
/-- The family as a sum over tuples of letters. -/
lemma ev_eq_rawCoef {ζ : Λ → ℝ} {R : ℝ} (hζ : ∀ x, |ζ x| ≤ R) :
    P.ev ζ = ∑' x : Fin n → Λ, (∏ j, ζ (x j)) • P.rawCoef hn x := by
  have hs : Summable (P.term ζ) := h.summable_ev hA (fun x => zero_le_one.trans (hw x)) hn (s := |R|) fun x =>
    ((hζ x).trans (le_abs_self R)).trans (le_mul_of_one_le_right (abs_nonneg R) (hw x))
  have ha : Summable P.a := by
    refine Summable.of_norm_bounded (h.summable hA fun x => zero_le_one.trans (hw x)) fun i => ?_
    exact (norm_le_pairNorm hA _).trans (le_mul_of_one_le_right (pairNorm_nonneg hA _) (one_le_mprod hw _))
  have h1 := (hs.hasSum.tsum_fiberwise (P.tup hn)).tsum_eq
  unfold ev
  rw [← h1]
  refine tsum_congr fun x => ?_
  unfold rawCoef
  rw [← tsum_const_smul'']
  refine tsum_congr fun i => ?_
  unfold term
  rw [P.mprod_tup hn]
  have : P.tup hn i.1 = x := i.2
  rw [this]

include hA hw h in
/-- **Polarization.** Signed sums of values at sums of fields give the symmetrized coefficients. -/
theorem polar_sum {Y : Fin n → Λ → ℝ} {R : ℝ} (hY : ∀ j x, |Y j x| ≤ R) :
    ((n.factorial : ℝ)⁻¹) • ∑ S : Finset (Fin n), ((-1 : ℝ) ^ (n + S.card)) • P.ev (fun x => ∑ j ∈ S, Y j x) =
      ∑' x : Fin n → Λ, (∏ j, Y j (x j)) • P.symCoef hn x := by
  classical
  have hR0 : 0 ≤ |R| := abs_nonneg R
  have hYR : ∀ j x, |Y j x| ≤ |R| := fun j x => (hY j x).trans (le_abs_self R)
  have hsumb : ∀ (S : Finset (Fin n)) x, |∑ j ∈ S, Y j x| ≤ n * |R| := fun S x => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      fun _ _ _ => abs_nonneg _).trans ?_)
    calc _ ≤ ∑ _j : Fin n, |R| := Finset.sum_le_sum fun j _ => hYR j x
      _ = _ := by simp
  have hprod : ∀ (f : Fin n → Fin n) (x : Fin n → Λ), |∏ i, Y (f i) (x i)| ≤ |R| ^ n := fun f x =>
    abs_prod_le_pow fun i => hYR _ _
  -- values as sums over maps
  have h1 : ∀ S : Finset (Fin n), P.ev (fun x => ∑ j ∈ S, Y j x) =
      ∑' x : Fin n → Λ, (∑ f ∈ Fintype.piFinset (fun _ : Fin n => S), ∏ i, Y (f i) (x i)) • P.rawCoef hn x := fun S => by
    rw [ev_eq_rawCoef hn hA hw h (hsumb S)]
    exact tsum_congr fun x => by rw [Finset.prod_univ_sum]
  have hbS : ∀ (S : Finset (Fin n)) (x : Fin n → Λ),
      |∑ f ∈ Fintype.piFinset (fun _ : Fin n => S), ∏ i, Y (f i) (x i)| ≤ (n * |R|) ^ n := fun S x => by
    rw [← Finset.prod_univ_sum (fun _ : Fin n => S) fun i j => Y j (x i)]
    exact abs_prod_le_pow fun i => hsumb S _
  have h2 : ∑ S : Finset (Fin n), ((-1 : ℝ) ^ (n + S.card)) • P.ev (fun x => ∑ j ∈ S, Y j x) =
      ∑' x : Fin n → Λ, (∑ π : Equiv.Perm (Fin n), ∏ i, Y (π i) (x i)) • P.rawCoef hn x := by
    simp only [h1]
    have h3 : ∀ S : Finset (Fin n), ((-1 : ℝ) ^ (n + S.card)) • ∑' x : Fin n → Λ,
        (∑ f ∈ Fintype.piFinset (fun _ : Fin n => S), ∏ i, Y (f i) (x i)) • P.rawCoef hn x =
        ∑' x : Fin n → Λ, ((-1 : ℝ) ^ (n + S.card) *
          ∑ f ∈ Fintype.piFinset (fun _ : Fin n => S), ∏ i, Y (f i) (x i)) • P.rawCoef hn x := fun S => by
      rw [← (rawCoef_summable hn hA hw h (hbS S)).tsum_const_smul]
      exact tsum_congr fun x => by rw [smul_smul]
    simp only [h3]
    rw [← Summable.tsum_finsetSum fun S _ => by
      refine rawCoef_summable hn hA hw h (R := (n * |R|) ^ n) fun x => ?_
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hbS S x]
    refine tsum_congr fun x => ?_
    rw [← Finset.sum_smul, sum_signed_maps fun f => ∏ i, Y (f i) (x i)]
  rw [h2]
  -- each permutation is moved to the coefficient
  have h4 : ∀ π : Equiv.Perm (Fin n), Summable fun x : Fin n → Λ => (∏ i, Y (π i) (x i)) • P.rawCoef hn x := fun π =>
    rawCoef_summable hn hA hw h (hprod π)
  have h5 : ∀ π : Equiv.Perm (Fin n), Summable fun x : Fin n → Λ => (∏ j, Y j (x j)) • P.rawCoef hn (x ∘ π) := fun π => by
    have h6 := (Equiv.arrowCongr π.symm (Equiv.refl Λ)).summable_iff.mpr (h4 π)
    refine h6.congr fun x => ?_
    change (∏ i, Y (π i) (x (π i))) • P.rawCoef hn (x ∘ π) = _
    rw [Equiv.prod_comp π fun j => Y j (x j)]
  have h7 : ∀ π : Equiv.Perm (Fin n), ∑' x : Fin n → Λ, (∏ i, Y (π i) (x i)) • P.rawCoef hn x =
      ∑' x : Fin n → Λ, (∏ j, Y j (x j)) • P.rawCoef hn (x ∘ π) := fun π => by
    rw [← (Equiv.arrowCongr π.symm (Equiv.refl Λ)).tsum_eq]
    refine tsum_congr fun x => ?_
    change (∏ i, Y (π i) (x (π i))) • P.rawCoef hn (x ∘ π) = _
    rw [Equiv.prod_comp π fun j => Y j (x j)]
  have h8 : ∑' x : Fin n → Λ, (∑ π : Equiv.Perm (Fin n), ∏ i, Y (π i) (x i)) • P.rawCoef hn x =
      ∑ π : Equiv.Perm (Fin n), ∑' x : Fin n → Λ, (∏ j, Y j (x j)) • P.rawCoef hn (x ∘ π) := by
    simp only [Finset.sum_smul]
    rw [Summable.tsum_finsetSum fun π _ => h4 π]
    exact Finset.sum_congr rfl fun π _ => h7 π
  rw [h8, ← Summable.tsum_finsetSum fun π _ => h5 π, ← (summable_sum fun π _ => h5 π).tsum_const_smul]
  refine tsum_congr fun x => ?_
  unfold symCoef
  rw [← Finset.smul_sum, smul_comm]

/-- The unit field at one letter. -/
def delta [DecidableEq Λ] (x y : Λ) : ℝ := if y = x then 1 else 0

include hA hw h in
/-- The symmetrized coefficient from the values at sums of unit fields. -/
theorem symCoef_eq [DecidableEq Λ] (z : Fin n → Λ) : P.symCoef hn z = ((n.factorial : ℝ)⁻¹) •
    ∑ S : Finset (Fin n), ((-1 : ℝ) ^ (n + S.card)) • P.ev (fun x => ∑ j ∈ S, delta (z j) x) := by
  rw [polar_sum hn hA hw h (Y := fun j => delta (z j)) (R := 1) fun j x => by unfold delta; split_ifs <;> simp,
    tsum_eq_single z]
  · simp [delta]
  · intro x hx
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    rw [Finset.prod_eq_zero (Finset.mem_univ j), zero_smul]
    unfold delta; rw [ite_eq_right hj]

include hA hw h in
/-- The family as a sum of symmetrized coefficients. -/
theorem ev_eq_symCoef {ζ : Λ → ℝ} {R : ℝ} (hζ : ∀ x, |ζ x| ≤ R) :
    P.ev ζ = ∑' x : Fin n → Λ, (∏ j, ζ (x j)) • P.symCoef hn x := by
  classical
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hc : ∀ x : Fin n → Λ, |∏ j, ζ (x j)| ≤ |R| ^ n := fun x =>
    abs_prod_le_pow fun i => (hζ _).trans (le_abs_self R)
  have h4 := rawCoef_summable hn hA hw h hc
  have h5 : ∀ π : Equiv.Perm (Fin n), Summable fun x : Fin n → Λ => (∏ j, ζ (x j)) • P.rawCoef hn (x ∘ π) := fun π => by
    have h6 := (Equiv.arrowCongr π.symm (Equiv.refl Λ)).summable_iff.mpr h4
    refine h6.congr fun x => ?_
    change (∏ i, ζ (x (π i))) • P.rawCoef hn (x ∘ π) = _
    rw [Equiv.prod_comp π fun j => ζ (x j)]
  have h7 : ∀ π : Equiv.Perm (Fin n), ∑' x : Fin n → Λ, (∏ j, ζ (x j)) • P.rawCoef hn (x ∘ π) = P.ev ζ := fun π => by
    rw [ev_eq_rawCoef hn hA hw h hζ, ← (Equiv.arrowCongr π.symm (Equiv.refl Λ)).tsum_eq
      fun x : Fin n → Λ => (∏ j, ζ (x j)) • P.rawCoef hn x]
    refine tsum_congr fun x => ?_
    change _ = (∏ i, ζ (x (π i))) • P.rawCoef hn (x ∘ π)
    rw [Equiv.prod_comp π fun j => ζ (x j)]
  unfold symCoef
  have h8 : ∀ x : Fin n → Λ, (∏ j, ζ (x j)) • ((n.factorial : ℝ)⁻¹ • ∑ π : Equiv.Perm (Fin n), P.rawCoef hn (x ∘ π)) =
      (n.factorial : ℝ)⁻¹ • ∑ π : Equiv.Perm (Fin n), (∏ j, ζ (x j)) • P.rawCoef hn (x ∘ π) := fun x => by
    rw [smul_comm, Finset.smul_sum]
  simp only [h8]
  rw [(summable_sum fun π _ => h5 π).tsum_const_smul, Summable.tsum_finsetSum fun π _ => h5 π]
  simp only [h7]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hf, one_smul]

end Eval

end Fam

end PCMMassGap
