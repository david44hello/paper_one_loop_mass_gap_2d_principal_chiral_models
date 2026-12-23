-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumPair30B
import Mathlib

/-!
# Section 3, the vacuum part: the logarithm of the gas of a smooth pair

* `clusAct_smooth`: connected sums of a smooth pair are smooth.
* `loadAct`: the part of a pair with loads in a given set. The part with loads at least `s₀` gains the
  factor `exp(-δ s₀)` if `δ` units of the exponent are given up.
* `maskAct`: a pair with its masks.
* `log_gas_smooth`: the logarithm of the masked gas is the sum of the connected sums over good supports,
  and a bounded pair that vanishes on good supports.

`[SharpO4, (5.29), (5.30), Section 5.6]`. No kernel and no density enters.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical MeasureTheory

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {t : ℝ} {R : ℕ}
  {Per : ℕ → Prop} {A w : ℝ} {P Q : ActPair M}

/-! ### 1. Sums, negatives and parts of smooth pairs -/

lemma ActPair.Plain.add (h : P.Plain Per) (k : Q.Plain Per) : (addAct P Q).Plain Per := by
  constructor
  · intro l q h1
    rcases ne_zero_or_of_add h1 with h2 | h2
    · exact h.lat l q h2
    · exact k.lat l q h2
  · intro m _ hm l V h1
    rcases ne_zero_or_of_add h1 with h2 | h2
    · exact h.tor m hm l V h2
    · exact k.tor m hm l V h2

lemma ActPair.Plain.neg (h : P.Plain Per) : (negAct P).Plain Per :=
  ⟨fun l q h1 => h.lat l q (neg_ne_zero.mp h1), fun m _ hm l V h1 => h.tor m hm l V (neg_ne_zero.mp h1)⟩

lemma ActPair.Smooth.neg (h : P.Smooth T t R Per A w) : (negAct P).Smooth T t R Per A w := by
  constructor
  · obtain ⟨N, h1, h2, h3, h4⟩ := h.lat
    exact ⟨N, h1, h2, fun l a ha => (h3 l a ha).neg, h4⟩
  · intro m _ hm
    obtain ⟨N, h1, h2, h3, h4⟩ := h.tor m hm
    exact ⟨N, h1, h2, fun l a ha => (h3 l a ha).neg, h4⟩

lemma ActPair.Smooth.add {w' : ℝ} (h : P.Smooth T t R Per A w) (k : Q.Smooth T t R Per A w') :
    (addAct P Q).Smooth T t R Per A (w + w') := by
  constructor
  · obtain ⟨N, h1, h2, h3, h4⟩ := h.lat
    obtain ⟨N', k1, k2, k3, k4⟩ := k.lat
    exact ⟨fun l => N l + N' l, fun l => add_nonneg (h1 l) (k1 l),
      fun l hl => (ne_zero_or_of_add hl).elim (h2 l) (k2 l),
      fun l a ha => (h3 l a ha).add (k3 l a ha), h4.add k4⟩
  · intro m _ hm
    obtain ⟨N, h1, h2, h3, h4⟩ := h.tor m hm
    obtain ⟨N', k1, k2, k3, k4⟩ := k.tor m hm
    exact ⟨fun l => N l + N' l, fun l => add_nonneg (h1 l) (k1 l),
      fun l hl => (ne_zero_or_of_add hl).elim (h2 l) (k2 l),
      fun l a ha => (h3 l a ha).add (k3 l a ha), h4.add k4⟩

/-- The labels of a pair with loads in `p`. -/
noncomputable def loadAct (p : ℕ → Prop) (P : ActPair M) : ActPair M where
  lat l q := if p l.2 then P.lat l q else 0
  tor m l V := if p l.2 then P.tor m l V else 0

lemma loadAct_str (p : ℕ → Prop) (h : P.Str R Per) : (loadAct p P).Str R Per := by
  constructor
  · intro l q h1
    simp only [loadAct] at h1
    split_ifs at h1
    · exact h.lat_shape l q h1
    · exact absurd rfl h1
  · intro l q q' h1
    simp only [loadAct, h.lat_local l q q' h1]
  · intro l
    simp only [loadAct]
    split_ifs
    · exact h.lat_meas l
    · exact measurable_const
  · intro l u v q
    simp only [loadAct, h.lat_spin]
  · intro l g q
    have h1 := h.lat_square l g q
    simp only [loadAct, h1]
    rfl
  · intro m _ hm l V h1
    simp only [loadAct] at h1
    split_ifs at h1
    · exact h.tor_shape m hm l V h1
    · exact absurd rfl h1
  · intro m _ hm l V V' h1
    simp only [loadAct, h.tor_local m hm l V V' h1]
  · intro m _ hm l
    simp only [loadAct]
    split_ifs
    · exact h.tor_meas m hm l
    · exact measurable_const
  · intro m _ hm o l V h1 h2 h3
    have h4 := h.compat m hm o l V h1 h2 h3
    simp only [loadAct, h4]
    rfl

lemma loadAct_plain (p : ℕ → Prop) (h : P.Plain Per) : (loadAct p P).Plain Per := by
  constructor
  · intro l q h1
    simp only [loadAct] at h1
    split_ifs at h1
    · exact h.lat l q h1
    · exact absurd rfl h1
  · intro m _ hm l V h1
    simp only [loadAct] at h1
    split_ifs at h1
    · exact h.tor m hm l V h1
    · exact absurd rfl h1

lemma hitLe_load {Site Bond : Type*} [DecidableEq Site] {A' : ℝ} {N : CLabel Site Bond → ℝ}
    (h0 : ∀ l, 0 ≤ N l) (h : HitLe A w N) (hA : A' ≤ A) {p : ℕ → Prop} {s₀ : ℕ} (hp : ∀ s, p s → s₀ ≤ s) :
    HitLe A' (Real.exp (-((A - A') * s₀)) * w) fun l => if p l.2 then N l else 0 := by
  intro x Λ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h x Λ) (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  dsimp only
  split_ifs with h1
  · rw [← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (h0 l)
    have h2 : (s₀ : ℝ) ≤ l.2 := by exact_mod_cast hp _ h1
    nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hA)]
  · rw [mul_zero]; exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (h0 l))

/-- Loads at least `s₀` gain a factor for each unit of exponent that is given up. -/
lemma loadAct_smooth {A' : ℝ} (h : P.Smooth T t R Per A w) (hA : A' ≤ A) {p : ℕ → Prop} {s₀ : ℕ}
    (hp : ∀ s, p s → s₀ ≤ s) :
    (loadAct p P).Smooth T t R Per A' (Real.exp (-((A - A') * s₀)) * w) := by
  constructor
  · obtain ⟨N, h1, h2, h3, h4⟩ := h.lat
    refine ⟨fun l => if p l.2 then N l else 0, fun l => ?_, fun l hl => ?_, fun l a ha => ?_,
      hitLe_load h1 h4 hA hp⟩
    · dsimp only; split_ifs
      · exact h1 l
      · exact le_rfl
    · dsimp only at hl
      split_ifs at hl
      · exact h2 l hl
      · exact absurd rfl hl
    · simp only [loadAct]
      split_ifs
      · exact h3 l a ha
      · exact C8Bound.zero le_rfl
  · intro m _ hm
    obtain ⟨N, h1, h2, h3, h4⟩ := h.tor m hm
    refine ⟨fun l => if p l.2 then N l else 0, fun l => ?_, fun l hl => ?_, fun l a ha => ?_,
      hitLe_load h1 h4 hA hp⟩
    · dsimp only; split_ifs
      · exact h1 l
      · exact le_rfl
    · dsimp only at hl
      split_ifs at hl
      · exact h2 l hl
      · exact absurd rfl hl
    · simp only [loadAct]
      split_ifs
      · exact h3 l a ha
      · exact C8Bound.zero le_rfl

/-! ### 2. Summability -/

lemma hitLe_summable {Site Bond : Type*} [DecidableEq Site] [DecidableEq Bond] {N : CLabel Site Bond → ℝ}
    (hA : 0 ≤ A) (h0 : ∀ l, 0 ≤ N l) (h : HitLe A w N) {X : Finset Site} (hX : X.Nonempty) :
    Summable fun s : ℕ => N ((X, ∅), s) := by
  obtain ⟨x, hx⟩ := hX
  refine summable_of_sum_le (c := w) (fun s => h0 _) fun S => ?_
  have hinj : Function.Injective fun s : ℕ => (((X, (∅ : Finset Bond)), s) : CLabel Site Bond) :=
    fun s s' hs => (Prod.mk.inj hs).2
  refine le_trans ?_ (h x (S.image fun s => ((X, ∅), s)))
  rw [Finset.filter_true_of_mem fun l hl => by
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hl; exact hx, Finset.sum_image fun a _ b _ hab => hinj hab]
  exact Finset.sum_le_sum fun s _ => le_mul_of_one_le_left (h0 _) (Real.one_le_exp (by positivity))

/-- On a good support the activities are summable over the loads. -/
lemma ActPair.Smooth.summable (hA : 0 ≤ A) (ht : 0 < t) (h0 : P.Str R Per) (h : P.Smooth T t R Per A w)
    {m : ℕ} [NeZero m] (hm : Per m) {X : Finset (TorusSite m)} {V : TorusConfig M m}
    (hV : GoodOnTorus M m t X V) : Summable fun s : ℕ => P.tor m ((X, ∅), s) V := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · refine summable_zero.congr fun s => ?_
    by_contra h1
    exact Finset.not_nonempty_empty (h0.tor_shape m hm _ V fun h2 => h1 h2.symm).2.1
  · obtain ⟨N, h1, h2, h3, h4⟩ := h.tor m hm
    obtain ⟨a, ha⟩ := hX
    exact Summable.of_norm_bounded (hitLe_summable hA h1 h4 ⟨a, ha⟩) fun s =>
      (h3 ((X, ∅), s) a ha).abs_le (smallOnTorus_of_goodOnTorus ht hV)

lemma ActPair.Reg.summable (hA : 0 ≤ A) (h : P.Reg R Per A w) {m : ℕ} [NeZero m] (hm : Per m)
    (X : Finset (TorusSite m)) (V : TorusConfig M m) : Summable fun s : ℕ => P.tor m ((X, ∅), s) V := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · refine summable_zero.congr fun s => ?_
    by_contra h1
    exact Finset.not_nonempty_empty (h.tor_shape m hm _ V fun h2 => h1 h2.symm).2.1
  · obtain ⟨N, h1, h2, h3, h4⟩ := h.tor_bound m hm
    exact Summable.of_norm_bounded (hitLe_summable hA h1 h4 hX) fun s => h3 ((X, ∅), s) V

lemma goodTotal_add (hA : 0 ≤ A) (ht : 0 < t) {w' : ℝ} (hP : P.Str R Per) (hQ : Q.Str R Per)
    (h : P.Smooth T t R Per A w) (k : Q.Smooth T t R Per A w') {m : ℕ} [NeZero m] (hm : Per m)
    (V : TorusConfig M m) :
    (addAct P Q).goodTotal t m V = P.goodTotal t m V + Q.goodTotal t m V := by
  rw [ActPair.goodTotal_eq, ActPair.goodTotal_eq, ActPair.goodTotal_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun X _ => ?_
  split_ifs with hX
  · exact (h.summable hA ht hP hm hX).tsum_add (k.summable hA ht hQ hm hX)
  · rw [add_zero]

lemma total_add (hA : 0 ≤ A) {w' : ℝ} (h : P.Reg R Per A w) (k : Q.Reg R Per A w') {m : ℕ} [NeZero m]
    (hm : Per m) (V : TorusConfig M m) : (addAct P Q).total m V = P.total m V + Q.total m V := by
  rw [ActPair.total_eq, ActPair.total_eq, ActPair.total_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun X _ => (h.summable hA hm X V).tsum_add (k.summable hA hm X V)

lemma goodTotal_neg (P : ActPair M) (t : ℝ) (m : ℕ) [NeZero m] (V : TorusConfig M m) :
    (negAct P).goodTotal t m V = -P.goodTotal t m V := by
  rw [ActPair.goodTotal_eq, ActPair.goodTotal_eq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun X _ => ?_
  split_ifs
  · exact tsum_neg
  · rw [neg_zero]

lemma total_neg (P : ActPair M) (m : ℕ) [NeZero m] (V : TorusConfig M m) :
    (negAct P).total m V = -P.total m V := by
  rw [ActPair.total_eq, ActPair.total_eq, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun X _ => tsum_neg

/-- Splitting the good sum of a pair by the loads. -/
lemma goodTotal_split (hA : 0 ≤ A) (ht : 0 < t) (hP : P.Str R Per) (h : P.Smooth T t R Per A w)
    (S : ℕ) {m : ℕ} [NeZero m] (hm : Per m) (V : TorusConfig M m) :
    P.goodTotal t m V =
      (∑ X : Finset (TorusSite m), if GoodOnTorus M m t X V then
        ∑ s ∈ Finset.range S, P.tor m ((X, ∅), s) V else 0) +
      (loadAct (fun s => S ≤ s) P).goodTotal t m V := by
  rw [ActPair.goodTotal_eq, ActPair.goodTotal_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun X _ => ?_
  split_ifs with hX
  · have hs := h.summable hA ht hP hm hX
    have h1 : ∀ s : ℕ, P.tor m ((X, ∅), s) V = (if s < S then P.tor m ((X, ∅), s) V else 0) +
        (loadAct (fun s => S ≤ s) P).tor m ((X, ∅), s) V := fun s => by
      simp only [loadAct]
      by_cases h2 : s < S
      · simp [h2]
      · simp [h2, not_lt.mp h2]
    have h2 : Summable fun s : ℕ => if s < S then P.tor m ((X, ∅), s) V else 0 :=
      summable_of_ne_finset_zero (s := Finset.range S) fun s hs => ite_eq_right (by simpa using hs)
    have h3 : Summable fun s : ℕ => (loadAct (fun s => S ≤ s) P).tor m ((X, ∅), s) V :=
      (hs.sub h2).congr fun s => by linarith [h1 s]
    rw [tsum_congr h1, h2.tsum_add h3]
    congr 1
    rw [tsum_eq_sum (s := Finset.range S) fun s hs => ite_eq_right (by simpa using hs)]
    exact Finset.sum_congr rfl fun s hs => ite_eq_left (Finset.mem_range.mp hs)
  · rw [add_zero]

/-! ### 3. Eight derivatives of connected sums -/

/-- Eight derivatives of a connected sum, measured from a site of the union. The factor `(1 + D)^64` is paid
once for the change of the base site. -/
theorem clus_C8 {S : Type*} [DecidableEq S] (d : S → S → ℕ) (tri : ∀ a b c, d a c ≤ d a b + d b c)
    (ht : 0 ≤ t) {dom : Finset S → Set (S → M.G)} (hdom : ∀ X Y, X ⊆ Y → dom Y ⊆ dom X)
    {k : Finset S → ℕ → (S → M.G) → ℝ} {N : Finset S → ℕ → ℝ} (hN : ∀ X s, 0 ≤ N X s)
    (hk0 : ∀ s q, k ∅ s q = 0)
    (hk : ∀ X s, ∀ b ∈ X, C8Bound M T (fun x => (d b x : ℝ)) t (dom X) (k X s) (N X s))
    {Y : Finset S} {s : ℕ} {a : S} {D : ℕ} (hD : ∀ x ∈ Y, d a x ≤ D) :
    C8Bound M T (fun x => (d a x : ℝ)) t (dom Y) (fun q => clusG 1 logCoef (fun X s => k X s q) Y s)
      ((1 + (D : ℝ)) ^ 64 * (8 ^ 8 * clusG 1 absCoef (fun X s => 256 * N X s) Y s)) := by
  have hc1 : (1 : ℝ) ≤ (1 + (D : ℝ)) ^ 8 := one_le_pow₀ (by linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)])
  have hloc : ∀ X ⊆ Y, ∀ s', C8Bound M T (fun x => (d a x : ℝ)) (t / (1 + (D : ℝ)) ^ 8) (dom Y)
      (k X s') (N X s') := by
    intro X hX s'
    rcases X.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · exact (C8Bound.zero (hN _ _)).congr (funext fun q => hk0 s' q)
    · refine (hk X s' b hb).mono (hdom X Y hX) le_rfl fun x => ⟨by positivity, ?_⟩
      have h1 : (d a x : ℝ) ≤ D + d b x := by exact_mod_cast (tri a b x).trans (by have := hD b (hX hb); omega)
      have h2 : 1 + (d a x : ℝ) ≤ (1 + D) * (1 + d b x) := by
        nlinarith [mul_nonneg (Nat.cast_nonneg D : (0 : ℝ) ≤ D) (Nat.cast_nonneg (d b x) : (0 : ℝ) ≤ d b x)]
      have h3 : (1 + (d a x : ℝ)) ^ 8 ≤ (1 + (D : ℝ)) ^ 8 * (1 + d b x) ^ 8 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h2 8
      calc t / (1 + (D : ℝ)) ^ 8 * (1 + (d a x : ℝ)) ^ 8
          ≤ t / (1 + (D : ℝ)) ^ 8 * ((1 + (D : ℝ)) ^ 8 * (1 + d b x) ^ 8) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = t * (1 + d b x) ^ 8 := by field_simp
  have hterm : ∀ n ∈ Finset.Icc 1 s, ∀ γ ∈ clusIdx Y s n, C8Bound M T (fun x => (d a x : ℝ))
      (t / (1 + (D : ℝ)) ^ 8) (dom Y)
      (fun q => logCoef n (meetRel fun i => (γ i).1) * ∏ i, k (γ i).1 (γ i).2 q)
      (8 ^ 8 * (absCoef n (meetRel fun i => (γ i).1) * ∏ i, 256 * N (γ i).1 (γ i).2)) := by
    intro n hn γ hγ
    refine ((C8Bound.prod Finset.univ fun i _ => hloc _ (clusIdx_sub hγ i).1 _).const_mul _).weaken
      subset_rfl ?_
    rw [Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    have h3 : 0 ≤ ∏ i, N (γ i).1 (γ i).2 := Finset.prod_nonneg fun i _ => hN _ _
    have h4 := succ_pow_eight_le (Finset.mem_Icc.mp hn).1
    calc |logCoef n (meetRel fun i => (γ i).1)| * (8 ^ 8 * ((n : ℝ) + 1) ^ 8 * ∏ i, N (γ i).1 (γ i).2)
        ≤ |logCoef n (meetRel fun i => (γ i).1)| * (8 ^ 8 * 256 ^ n * ∏ i, N (γ i).1 (γ i).2) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ h3) (abs_nonneg _)
          exact mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by unfold absCoef; ring
  have hall := C8Bound.sum (Finset.Icc 1 s) fun n hn => C8Bound.sum (clusIdx Y s n) (hterm n hn)
  refine (hall.rescale hc1).weaken subset_rfl (le_of_eq ?_)
  unfold clusG
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun γ _ => ?_
  ring

lemma exp_mul_256_le {s : ℕ} (hs : 1 ≤ s) (B : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (B * s) * (256 * x) ≤ Real.exp ((B + 6) * s) * x := by
  have h1 : (256 : ℝ) ≤ Real.exp (6 * s) := by
    have h2 : (6 : ℝ) ≤ 6 * s := by
      have : (1 : ℝ) ≤ s := by exact_mod_cast hs
      linarith
    refine le_trans ?_ (Real.exp_le_exp.mpr h2)
    have h3 := Real.exp_one_gt_d9
    calc (256 : ℝ) ≤ 2.7 ^ 6 := by norm_num
      _ ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) (by linarith) 6
      _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
  calc Real.exp (B * s) * (256 * x) = Real.exp (B * s) * 256 * x := by ring
    _ ≤ Real.exp (B * s) * Real.exp (6 * s) * x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) hx
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

lemma pow_64_le (hR : 1 ≤ R) (s : ℕ) :
    (1 + ((16 * R * s : ℕ) : ℝ)) ^ 64 ≤ (17 * (R : ℝ)) ^ 64 * Real.exp (64 * s) := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have h1 : 1 + (s : ℝ) ≤ Real.exp s := by linarith [Real.add_one_le_exp (s : ℝ)]
  have h2 : 1 + ((16 * R * s : ℕ) : ℝ) ≤ 17 * R * Real.exp s := by
    push_cast
    have h3 : 17 * (R : ℝ) * (1 + s) ≤ 17 * R * Real.exp s := mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ R) hs]
  calc (1 + ((16 * R * s : ℕ) : ℝ)) ^ 64 ≤ (17 * R * Real.exp s) ^ 64 :=
        pow_le_pow_left₀ (by positivity) h2 64
    _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; norm_num

/-- The norm of the majorants of connected sums, with the factor for the change of the base site. -/
lemma clus_smooth_hit (G_kp : KoteckyPreissFacts) {Site : Type} [DecidableEq Site]
    {N : Finset Site → ℕ → ℝ} (hR : 1 ≤ R) (hw : 0 ≤ w) (hKw : siteConst R * w ≤ 1) (h0 : ∀ X s, 0 ≤ N X s)
    (hok : PolyOk (siteConst R) N) (h : PolyHit (A + 71) w N) :
    PolyHit A (8 ^ 8 * (17 * (R : ℝ)) ^ 64 * w) fun Y s =>
      (1 + ((16 * R * s : ℕ) : ℝ)) ^ 64 * (8 ^ 8 * clusG 1 absCoef (fun X s => 256 * N X s) Y s) := by
  have hK : 0 < siteConst R := by linarith [one_le_siteConst R]
  have hhit : PolyHit ((A + 64) + 1) w fun X s => 256 * N X s := by
    intro x Λ
    refine (Finset.sum_le_sum fun p _ => ?_).trans (h x Λ)
    by_cases h1 : N p.1 p.2 = 0
    · dsimp only; rw [h1, mul_zero, mul_zero, mul_zero]
    · have h2 := exp_mul_256_le (hok _ _ h1).2.1 (A + 64 + 1) (h0 p.1 p.2)
      rwa [show A + 64 + 1 + 6 = A + 71 by ring] at h2
  have hmain := clus_hit G_kp hK hw hKw (fun X s => mul_nonneg (by norm_num) (h0 X s))
    (fun X s h1 => hok X s (right_ne_zero_of_mul h1)) hhit
  intro x Λ
  have h1 := mul_le_mul_of_nonneg_left (hmain x Λ) (by positivity : (0 : ℝ) ≤ 8 ^ 8 * (17 * (R : ℝ)) ^ 64)
  refine le_trans ?_ h1
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  have h2 : 0 ≤ clusG 1 absCoef (fun X s => 256 * N X s) p.1 p.2 :=
    clusG_nonneg (fun X s => mul_nonneg (by norm_num) (h0 X s)) _ _
  calc Real.exp (A * p.2) * ((1 + ((16 * R * p.2 : ℕ) : ℝ)) ^ 64 *
        (8 ^ 8 * clusG 1 absCoef (fun X s => 256 * N X s) p.1 p.2))
      ≤ Real.exp (A * p.2) * ((17 * (R : ℝ)) ^ 64 * Real.exp (64 * p.2) *
        (8 ^ 8 * clusG 1 absCoef (fun X s => 256 * N X s) p.1 p.2)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_64_le hR _) ?_) (Real.exp_pos _).le
        positivity
    _ = 8 ^ 8 * (17 * (R : ℝ)) ^ 64 * (Real.exp ((A + 64) * p.2) *
        clusG 1 absCoef (fun X s => 256 * N X s) p.1 p.2) := by
        rw [add_mul, Real.exp_add]; ring

/-- **Connected sums of a smooth pair are smooth.** -/
theorem clusAct_smooth (G_kp : KoteckyPreissFacts) (hR : 1 ≤ R) (ht : 0 ≤ t) (hw : 0 ≤ w)
    (hKw : siteConst R * w ≤ 1) (h0 : P.Str R Per) (h : P.Smooth T t R Per (A + 71) w) :
    (clusAct 1 P).Smooth T t R Per A (8 ^ 8 * (17 * (R : ℝ)) ^ 64 * w) := by
  have hcoef : ∀ n (r : Fin n → Fin n → Prop), absCoef n r ≠ 0 → ursOf r ≠ 0 :=
    fun n r => ursOf_ne_zero_of_absCoef
  have h256 : ∀ x : ℝ, 256 * x ≠ 0 → x ≠ 0 := fun x hx => right_ne_zero_of_mul hx
  constructor
  · obtain ⟨N, h1, h2, h3, h4⟩ := h.lat
    have hok : PolyOk (siteConst R) fun X s => N ((X, ∅), s) := fun X s h5 =>
      ⟨(h2 _ h5).2.1, (h2 _ h5).1, by
        have h6 : (X.card : ℝ) ≤ ((s * (16 * R + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast (h2 _ h5).2.2.2.card_le
        unfold siteConst; push_cast at h6 ⊢; linarith⟩
    refine ⟨fun l => if l.1.2 = ∅ then (1 + ((16 * R * l.2 : ℕ) : ℝ)) ^ 64 *
      (8 ^ 8 * clusG 1 absCoef (fun X s => 256 * N ((X, ∅), s)) l.1.1 l.2) else 0, fun l => ?_, ?_, ?_,
      hitLe_of_polyHit (clus_smooth_hit G_kp hR hw hKw (fun X s => h1 _) hok (polyHit_of_hitLe h4))⟩
    · dsimp only; split_ifs
      · exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
          (clusG_nonneg (fun X s => mul_nonneg (by norm_num) (h1 _)) _ _))
      · exact le_rfl
    · rintro ⟨⟨S, D⟩, s⟩ h5
      dsimp only at h5
      split_ifs at h5 with hD
      · subst hD
        exact latOk_clusG le_rfl hcoef (fun X s h6 => h2 _ (h256 _ h6))
          (right_ne_zero_of_mul (right_ne_zero_of_mul h5))
      · exact absurd rfl h5
    · rintro ⟨⟨Y, D⟩, s⟩ a ha
      by_cases hD : D = ∅
      swap
      · simp only [clusAct, hD, ite_false]; exact C8Bound.zero le_rfl
      subst hD
      simp only [clusAct, ite_true]
      have hgen : ∀ D : ℕ, (∀ x ∈ Y, latDistNat a x ≤ D) → _ := fun D hD =>
        clus_C8 (M := M) (T := T) (k := fun X s => P.lat ((X, ∅), s)) (N := fun X s => N ((X, ∅), s))
          (dom := fun X => {q | SmallOn M (4 * t) X q}) (Y := Y) (s := s) latDistNat latDistNat_triangle ht
          (fun X Y hXY q hq e h5 h6 => hq e (hXY h5) (hXY h6)) (fun X s => h1 _)
          (fun s q => by
            by_contra h5; exact Finset.not_nonempty_empty (h0.lat_shape _ q h5).2.1)
          (fun X s b hb => h3 ((X, ∅), s) b hb) hD
      by_cases h5 : clusG 1 absCoef (fun X s => 256 * N ((X, ∅), s)) Y s = 0
      · have h6 := hgen (Y.sup fun x => latDistNat a x) fun x hx => Finset.le_sup (f := fun x => latDistNat a x) hx
        rw [h5, mul_zero, mul_zero] at h6 ⊢
        exact h6
      · have h6 := latOk_clusG (R := R) le_rfl hcoef (fun X s h6 => h2 _ (h256 _ h6)) h5
        exact hgen (16 * R * s) fun x hx => (latDistNat_le_iff _ _ _).mp (h6.2.2.2.dist_le ha hx)
  · intro m _ hm
    obtain ⟨N, h1, h2, h3, h4⟩ := h.tor m hm
    have hok : PolyOk (siteConst R) fun X s => N ((X, ∅), s) := fun X s h5 =>
      ⟨(h2 _ h5).2.1, (h2 _ h5).1, by
        have h6 : (X.card : ℝ) ≤ ((s * (16 * R + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast (h2 _ h5).2.2.2.card_le
        unfold siteConst; push_cast at h6 ⊢; linarith⟩
    refine ⟨fun l => if l.1.2 = ∅ then (1 + ((16 * R * l.2 : ℕ) : ℝ)) ^ 64 *
      (8 ^ 8 * clusG 1 absCoef (fun X s => 256 * N ((X, ∅), s)) l.1.1 l.2) else 0, fun l => ?_, ?_, ?_,
      hitLe_of_polyHit (clus_smooth_hit G_kp hR hw hKw (fun X s => h1 _) hok (polyHit_of_hitLe h4))⟩
    · dsimp only; split_ifs
      · exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
          (clusG_nonneg (fun X s => mul_nonneg (by norm_num) (h1 _)) _ _))
      · exact le_rfl
    · rintro ⟨⟨S, D⟩, s⟩ h5
      dsimp only at h5
      split_ifs at h5 with hD
      · subst hD
        exact torOk_clusG le_rfl hcoef (fun X s h6 => h2 _ (h256 _ h6))
          (right_ne_zero_of_mul (right_ne_zero_of_mul h5))
      · exact absurd rfl h5
    · rintro ⟨⟨Y, D⟩, s⟩ a ha
      by_cases hD : D = ∅
      swap
      · simp only [clusAct, hD, ite_false]; exact C8Bound.zero le_rfl
      subst hD
      simp only [clusAct, ite_true]
      have hgen : ∀ D : ℕ, (∀ x ∈ Y, torusSiteDist m a x ≤ D) → _ := fun D hD =>
        clus_C8 (M := M) (T := T) (k := fun X s => P.tor m ((X, ∅), s)) (N := fun X s => N ((X, ∅), s))
          (dom := fun X => {q | SmallOnTorus M m (4 * t) X q}) (Y := Y) (s := s) (torusSiteDist m)
          (torusSiteDist_triangle m) ht
          (fun X Y hXY q hq e h5 h6 => hq e (hXY h5) (hXY h6)) (fun X s => h1 _)
          (fun s q => by
            by_contra h5; exact Finset.not_nonempty_empty (h0.tor_shape m hm _ q h5).2.1)
          (fun X s b hb => h3 ((X, ∅), s) b hb) hD
      by_cases h5 : clusG 1 absCoef (fun X s => 256 * N ((X, ∅), s)) Y s = 0
      · have h6 := hgen (Y.sup fun x => torusSiteDist m a x) fun x hx =>
          Finset.le_sup (f := fun x => torusSiteDist m a x) hx
        rw [h5, mul_zero, mul_zero] at h6 ⊢
        exact h6
      · have h6 := torOk_clusG (R := R) le_rfl hcoef (fun X s h6 => h2 _ (h256 _ h6)) h5
        exact hgen (16 * R * s) fun x hx => h6.2.2.2.dist_le ha hx

/-- Connected sums of a pair with empty inventories and connected supports have the same property. -/
lemma clusAct_plain (h : P.Plain Per) : (clusAct 1 P).Plain Per := by
  have hcoef : ∀ n (r : Fin n → Fin n → Prop), logCoef n r ≠ 0 → ursOf r ≠ 0 :=
    fun n r => ursOf_ne_zero_of_logCoef
  constructor
  · rintro ⟨⟨Y, D⟩, s⟩ q h1
    simp only [clusAct] at h1
    split_ifs at h1 with hD
    · exact ⟨hD, record_of_clusG le_rfl hcoef (fun X _ => LatConn X)
        (fun X Y _ _ hX hY p h2 h3 => hX.union hY h2 h3) (fun X s h2 => (h.lat _ q h2).2) h1⟩
    · exact absurd rfl h1
  · rintro m _ hm ⟨⟨Y, D⟩, s⟩ V h1
    simp only [clusAct] at h1
    split_ifs at h1 with hD
    · exact ⟨hD, record_of_clusG le_rfl hcoef (fun X _ => TorConn m X)
        (fun X Y _ _ hX hY p h2 h3 => hX.union hY h2 h3) (fun X s h2 => (h.tor m hm _ V h2).2) h1⟩
    · exact absurd rfl h1

/-! ### 4. Masks and the logarithm -/

/-- A pair with its masks: a label counts only if every bond inside its support is good. -/
noncomputable def maskAct (t : ℝ) (P : ActPair M) : ActPair M := addAct P (negAct (badAct t P))

lemma maskAct_lat (t : ℝ) (P : ActPair M) (l : LLab) (q : LatticeSite → M.G) :
    (maskAct t P).lat l q = if GoodOn M t l.1.1 q then P.lat l q else 0 := by
  simp only [maskAct, addAct, negAct, badAct]
  split_ifs <;> ring

lemma maskAct_tor (t : ℝ) (P : ActPair M) (m : ℕ) [NeZero m] (l : TLab m) (V : TorusConfig M m) :
    (maskAct t P).tor m l V = if GoodOnTorus M m t l.1.1 V then P.tor m l V else 0 := by
  have h : (maskAct t P).tor m l V = P.tor m l V + -(badAct t P).tor m l V := rfl
  rw [h, badAct_tor]
  split_ifs <;> ring

lemma maskAct_reg (hPer : ∀ m, Per m → 4 ≤ m) (ht : 0 < t) (h0 : P.Str R Per) (h : P.Smooth T t R Per A w) :
    (maskAct t P).Reg R Per A w := by
  refine (h0.add (badAct_str hPer t h0).neg).reg ?_ fun m _ hm => ?_
  · obtain ⟨N, h1, h2, h3, h4⟩ := h.lat
    refine ⟨N, h1, h2, fun l q => ?_, h4⟩
    rw [show (addAct P (negAct (badAct t P))).lat l q = (maskAct t P).lat l q from rfl, maskAct_lat]
    split_ifs with hg
    · rcases l.1.1.eq_empty_or_nonempty with he | ⟨a, ha⟩
      · have h5 : P.lat l q = 0 := by
          by_contra h5; exact Finset.not_nonempty_empty (he ▸ (h0.lat_shape _ q h5).2.1)
        rw [h5, abs_zero]; exact h1 l
      · exact (h3 l a ha).abs_le (smallOn_of_goodOn ht hg)
    · rw [abs_zero]; exact h1 l
  · obtain ⟨N, h1, h2, h3, h4⟩ := h.tor m hm
    refine ⟨N, h1, h2, fun l V => ?_, h4⟩
    rw [show (addAct P (negAct (badAct t P))).tor m l V = (maskAct t P).tor m l V from rfl, maskAct_tor]
    split_ifs with hg
    · rcases l.1.1.eq_empty_or_nonempty with he | ⟨a, ha⟩
      · have h5 : P.tor m l V = 0 := by
          by_contra h5; exact Finset.not_nonempty_empty (he ▸ (h0.tor_shape m hm _ V h5).2.1)
        rw [h5, abs_zero]; exact h1 l
      · exact (h3 l a ha).abs_le (smallOnTorus_of_goodOnTorus ht hg)
    · rw [abs_zero]; exact h1 l

lemma badAct_plain (t : ℝ) (h : P.Plain Per) : (badAct t P).Plain Per := by
  constructor
  · intro l q h1
    simp only [badAct] at h1
    split_ifs at h1
    · exact absurd rfl h1
    · exact h.lat l q h1
  · intro m _ hm l V h1
    rw [badAct_tor] at h1
    split_ifs at h1
    · exact absurd rfl h1
    · exact h.tor m hm l V h1

/-- A gas without seeds is the gas of sets with disjoint supports. -/
lemma vac_gasSum_empty {Site : Type} {Bond : Type*} [Fintype Site] [DecidableEq Site] [Fintype Bond] [DecidableEq Bond]
    (reg : Finset Site → ℝ) (seed : Finset Site → Finset Bond → ℝ) : gasSum reg seed ∅ = gasZ reg := by
  have hinj : Function.Injective fun X : Finset Site => (X, (∅ : Finset Bond)) := fun X Y h =>
    (Prod.mk.inj h).1
  unfold gasSum gasZ
  symm
  refine Finset.sum_bij (fun Γ _ => Γ.map ⟨_, hinj⟩) (fun Γ hΓ => ?_) (fun Γ _ Γ' _ h => ?_) (fun Γ hΓ => ?_)
    fun Γ _ => ?_
  · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hΓ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun γ hγ => ?_, ?_, ?_, ?_⟩
    · obtain ⟨X, hX, rfl⟩ := Finset.mem_map.mp hγ
      exact h1 X hX
    · intro γ hγ γ' hγ' hne
      obtain ⟨X, hX, rfl⟩ := Finset.mem_map.mp hγ
      obtain ⟨X', hX', rfl⟩ := Finset.mem_map.mp hγ'
      exact h2 hX hX' fun h => hne (congrArg (fun X : Finset Site => (X, (∅ : Finset Bond))) h)
    · intro γ hγ γ' hγ' _
      obtain ⟨X, hX, rfl⟩ := Finset.mem_map.mp hγ
      exact Finset.disjoint_empty_left _
    · refine Finset.eq_empty_of_forall_notMem fun e he => ?_
      obtain ⟨γ, hγ, he⟩ := Finset.mem_biUnion.mp he
      obtain ⟨X, hX, rfl⟩ := Finset.mem_map.mp hγ
      exact Finset.notMem_empty _ he
  · exact Finset.map_injective _ h
  · obtain ⟨-, h1, h2, -, h4⟩ := Finset.mem_filter.mp hΓ
    have h5 : ∀ γ ∈ Γ, γ.2 = ∅ := fun γ hγ => Finset.subset_empty.mp
      (h4 ▸ Finset.subset_biUnion_of_mem (Prod.snd : Finset Site × Finset Bond → Finset Bond) hγ)
    have h6 : (Γ.image Prod.fst).map ⟨_, hinj⟩ = Γ := by
      ext γ
      simp only [Finset.mem_map, Finset.mem_image, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨X, ⟨γ', h7, rfl⟩, rfl⟩
        have h8 : (γ'.1, (∅ : Finset Bond)) = γ' := Prod.ext rfl (h5 γ' h7).symm
        rwa [h8]
      · exact fun h7 => ⟨γ.1, ⟨γ, h7, rfl⟩, Prod.ext rfl (h5 γ h7).symm⟩
    refine ⟨Γ.image Prod.fst, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun X hX => ?_, ?_⟩, h6⟩
    · obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hX
      exact h1 γ hγ
    · intro X hX X' hX' hne
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hX)
      obtain ⟨γ', hγ', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hX')
      exact h2 hγ hγ' fun h => hne (congrArg Prod.fst h)
  · rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun X _ => (ite_eq_left rfl).symm

/-- **The logarithm of the masked gas of a smooth pair.** -/
theorem log_gas_smooth (G_kp : KoteckyPreissFacts) (hPer : ∀ m, Per m → 4 ≤ m) (hA : 0 ≤ A) (ht : 0 < t)
    (hw : 0 ≤ w) (hKw : siteConst R * w ≤ 1) (h0 : P.Str R Per) (hp : P.Plain Per)
    (h : P.Smooth T t R Per (A + 1) w) :
    ∃ C : ActPair M, C.Reg R Per A w ∧ C.Plain Per ∧ (∀ l q, GoodOn M t l.1.1 q → C.lat l q = 0) ∧
      (∀ m [NeZero m], ∀ l V, GoodOnTorus M m t l.1.1 V → C.tor m l V = 0) ∧
      ∀ m [NeZero m], Per m → ∀ V : TorusConfig M m,
        let Z := gasSum (Bond := TorusBond m) (maskedReg M m t V fun X => ∑' s : ℕ, P.tor m ((X, ∅), s) V)
          (fun _ _ => 0) ∅
        0 < Z ∧ Real.log Z = (clusAct 1 P).goodTotal t m V + C.total m V := by
  have hreg := maskAct_reg hPer ht h0 h
  have hplain : (maskAct t P).Plain Per := hp.add (badAct_plain t hp).neg
  refine ⟨badAct t (clusAct 1 (maskAct t P)), badAct_reg hPer t (clusAct_reg G_kp le_rfl hw hKw hreg),
    badAct_plain t (clusAct_plain hplain), fun l q hg => ?_, fun m _ l V hg => ?_,
    fun m _ hm V => ?_⟩
  · simp only [badAct]; exact ite_eq_left hg
  · rw [badAct_tor]; exact ite_eq_left hg
  intro Z
  have hK : 0 < siteConst R := by linarith [one_le_siteConst R]
  obtain ⟨N, h1, h2, h3, h4⟩ := hreg.tor_bound m hm
  have hok : PolyOk (siteConst R) fun X s => N ((X, ∅), s) := fun X s h5 =>
    ⟨(h2 _ h5).2.1, (h2 _ h5).1, by
      have h6 : (X.card : ℝ) ≤ ((s * (16 * R + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast (h2 _ h5).2.2.2.card_le
      unfold siteConst; push_cast at h6 ⊢; linarith⟩
  have hhit : PolyHit 1 w fun X s => N ((X, ∅), s) :=
    polyHit_of_hitLe (h4.mono h1 (by linarith) le_rfl)
  have hexp := gasZ_eq_exp G_kp hK hw hKw (k := fun X s => (maskAct t P).tor m ((X, ∅), s) V)
    (fun X s => h3 ((X, ∅), s) V) hok hhit
  have hZ : Z = Real.exp (∑ Y : Finset (TorusSite m), ∑' s : ℕ,
      (clusAct 1 (maskAct t P)).tor m ((Y, ∅), s) V) := by
    have h5 : Z = gasZ fun X => ∑' s : ℕ, (maskAct t P).tor m ((X, ∅), s) V := by
      change gasSum _ _ ∅ = _
      rw [vac_gasSum_empty]
      congr 1
      funext X
      simp only [maskedReg, maskAct_tor]
      split_ifs
      · rfl
      · exact tsum_zero.symm
    rw [h5, hexp]
    simp only [clusAct, ite_true]
  refine ⟨hZ ▸ Real.exp_pos _, ?_⟩
  rw [hZ, Real.log_exp, ActPair.goodTotal_eq, ActPair.total_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Y _ => ?_
  simp only [badAct_tor]
  split_ifs with hY
  · rw [tsum_zero, add_zero]
    refine tsum_congr fun s => ?_
    simp only [clusAct, ite_true]
    refine clusG_congr fun X hX s' _ => ?_
    rw [maskAct_tor, ite_eq_left (hY.mono hX)]
  · rw [zero_add]

end PCMMassGap
