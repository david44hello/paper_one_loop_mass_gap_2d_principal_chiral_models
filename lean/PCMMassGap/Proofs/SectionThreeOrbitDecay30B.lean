-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitCumulant30B
public import Mathlib.Data.Prod.Lex
public import Mathlib.Analysis.Complex.Exponential
import Mathlib

/-!
# Section 3, the canonical orbit: decay of connected contractions

`conn C l` is the connected Gaussian expectation of the monomials `l 0, l 1, ..., l r` with pair values
`C`. The monomial `l 0` is the anchored one. If `C x y` is at most `K exp(-ε δ(x, y))`, then `conn C l`
decays exponentially in the distance of the other clusters from the anchored one (`conn_decay`).

The proof does not use trees. Among the distances of the clusters from the anchored cluster there is a
gap of at least a fraction `1 / r` of the largest one. If the pair values across this gap are deleted,
the connected part vanishes. The change is bounded by the Lipschitz estimate.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

/-- Labels of the letters of `r + 1` monomials: the monomial and the place in it. -/
abbrev Lbl (r : ℕ) := Lex (Fin (r + 1) × ℕ)

section Conn

variable {X R : Type} [CommRing R] {r : ℕ}

/-- Labels of the monomial `t`. -/
def lab (l : Fin (r + 1) → List X) (t : Fin (r + 1)) : Finset (Lbl r) :=
  (Finset.range (l t).length).image fun k => toLex (t, k)

/-- Pair value of two labels. -/
def pv (C : X → X → R) (l : Fin (r + 1) → List X) (p q : Lbl r) : R :=
  match (l (ofLex p).1)[(ofLex p).2]?, (l (ofLex q).1)[(ofLex q).2]? with
  | some x, some y => C x y
  | _, _ => 0

/-- Labels of the monomials `t + 1`, `t ∈ S`. -/
def labsD (l : Fin (r + 1) → List X) (S : Finset (Fin r)) : Finset (Lbl r) :=
  S.biUnion fun t => lab l t.succ

/-- Labels of the anchored monomial and of the monomials `t + 1`, `t ∈ S`. -/
def labsN (l : Fin (r + 1) → List X) (S : Finset (Fin r)) : Finset (Lbl r) := lab l 0 ∪ labsD l S

/-- The connected Gaussian expectation of the monomials with pair values `C`. -/
noncomputable def conn (C : X → X → R) (l : Fin (r + 1) → List X) : R :=
  ursell (fun S => wick (pv C l) (labsN l S)) (fun S => wick (pv C l) (labsD l S)) Finset.univ

lemma mem_lab {l : Fin (r + 1) → List X} {t : Fin (r + 1)} {p : Lbl r} :
    p ∈ lab l t ↔ (ofLex p).1 = t ∧ (ofLex p).2 < (l t).length := by
  unfold lab
  rw [Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨rfl, Finset.mem_range.mp hk⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(ofLex p).2, Finset.mem_range.mpr h2, by rw [← h1]; rfl⟩

lemma mem_labsD {l : Fin (r + 1) → List X} {S : Finset (Fin r)} {p : Lbl r} :
    p ∈ labsD l S ↔ ∃ t ∈ S, (ofLex p).1 = t.succ ∧ (ofLex p).2 < (l t.succ).length := by
  unfold labsD
  rw [Finset.mem_biUnion]
  simp only [mem_lab]

lemma mem_labsN {l : Fin (r + 1) → List X} {S : Finset (Fin r)} {p : Lbl r} :
    p ∈ labsN l S ↔ ((ofLex p).1 = 0 ∧ (ofLex p).2 < (l 0).length) ∨
      ∃ t ∈ S, (ofLex p).1 = t.succ ∧ (ofLex p).2 < (l t.succ).length := by
  unfold labsN
  rw [Finset.mem_union, mem_lab, mem_labsD]

lemma labsD_empty (l : Fin (r + 1) → List X) : labsD l ∅ = ∅ := by
  unfold labsD; exact Finset.biUnion_empty

/-- Every label used in the connected part belongs to a letter. -/
lemma exists_letter {l : Fin (r + 1) → List X} {S : Finset (Fin r)} {p : Lbl r}
    (hp : p ∈ labsN l S) : ∃ x ∈ l (ofLex p).1, (l (ofLex p).1)[(ofLex p).2]? = some x := by
  have h : (ofLex p).2 < (l (ofLex p).1).length := by
    rcases mem_labsN.mp hp with ⟨h1, h2⟩ | ⟨t, _, h1, h2⟩
    · rw [h1]; exact h2
    · rw [h1]; exact h2
  exact ⟨_, List.getElem_mem h, List.getElem?_eq_getElem h⟩

lemma card_labsN_le (l : Fin (r + 1) → List X) (S : Finset (Fin r)) :
    (labsN l S).card ≤ ∑ t, (l t).length := by
  have hsub : labsN l S ⊆ Finset.univ.biUnion (lab l) := fun p hp => by
    rw [Finset.mem_biUnion]
    rcases mem_labsN.mp hp with h | ⟨t, _, h⟩
    · exact ⟨0, Finset.mem_univ _, mem_lab.mpr h⟩
    · exact ⟨t.succ, Finset.mem_univ _, mem_lab.mpr h⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ => ?_))
  exact Finset.card_image_le.trans (by simp)

lemma labsD_subset (l : Fin (r + 1) → List X) (S : Finset (Fin r)) : labsD l S ⊆ labsN l S :=
  Finset.subset_union_right

/-- The pair values of the letters of the monomials. -/
lemma pv_eq (C : X → X → R) {l : Fin (r + 1) → List X} {S : Finset (Fin r)} {p q : Lbl r}
    (hp : p ∈ labsN l S) (hq : q ∈ labsN l S) :
    ∃ x ∈ l (ofLex p).1, ∃ y ∈ l (ofLex q).1, ∀ C' : X → X → R, pv C' l p q = C' x y := by
  obtain ⟨x, hx, hx'⟩ := exists_letter hp
  obtain ⟨y, hy, hy'⟩ := exists_letter hq
  exact ⟨x, hx, y, hy, fun C' => by unfold pv; rw [hx', hy']⟩

lemma map_conn {R' : Type} [CommRing R'] (φ : R →+* R') (C : X → X → R) (l : Fin (r + 1) → List X) :
    φ (conn C l) = conn (fun x y => φ (C x y)) l := by
  unfold conn
  rw [map_ursell]
  have h : ∀ s : Finset (Lbl r), φ (wick (pv C l) s) = wick (pv (fun x y => φ (C x y)) l) s := fun s => by
    rw [map_wick]
    congr 1
    funext p q
    unfold pv
    split <;> simp
  simp only [h]

end Conn

/-! ### Bounds -/

/-- Lipschitz bound of the connected part in the pair values. -/
theorem conn_bounds (r N : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    ∃ K' : ℝ, 1 ≤ K' ∧ ∀ {A η : ℝ}, 0 ≤ A → 0 ≤ η → ∀ {X : Type} (l : Fin (r + 1) → List X)
      (c c' : Lbl r → Lbl r → RPair), ∑ t, (l t).length ≤ N →
      (∀ p ∈ labsN l Finset.univ, ∀ q ∈ labsN l Finset.univ, pairNorm A (c p q) ≤ K) →
      (∀ p ∈ labsN l Finset.univ, ∀ q ∈ labsN l Finset.univ, pairNorm A (c' p q) ≤ K) →
      (∀ p ∈ labsN l Finset.univ, ∀ q ∈ labsN l Finset.univ, pairNorm A (c p q - c' p q) ≤ η) →
      let U := fun c : Lbl r → Lbl r → RPair =>
        ursell (fun S => wick c (labsN l S)) (fun S => wick c (labsD l S)) Finset.univ
      pairNorm A (U c) ≤ K' ∧ pairNorm A (U c - U c') ≤ K' * η := by
  obtain ⟨K₁, hK₁, h1⟩ := wick_bounds (I := Lbl r) N hK
  obtain ⟨K₂, hK₂, h2⟩ := ursell_bounds (τ := Fin r) r hK₁
  refine ⟨K₂, hK₂, fun {A η} hA hη {X} l c c' hN hc hc' hcc => ?_⟩
  have hmono : ∀ S : Finset (Fin r), labsN l S ⊆ labsN l Finset.univ := fun S p hp => by
    rcases mem_labsN.mp hp with h | ⟨t, _, h⟩
    · exact mem_labsN.mpr (Or.inl h)
    · exact mem_labsN.mpr (Or.inr ⟨t, Finset.mem_univ _, h⟩)
  have hw : ∀ s ⊆ labsN l Finset.univ, pairNorm A (wick c s) ≤ K₁ ∧
      pairNorm A (wick c' s) ≤ K₁ ∧ pairNorm A (wick c s - wick c' s) ≤ K₁ * η := fun s hs => by
    have hcard : s.card ≤ N := (Finset.card_le_card hs).trans ((card_labsN_le l _).trans hN)
    have e1 := h1 hA hη c c' s hcard (fun i hi j hj => hc i (hs hi) j (hs hj))
      (fun i hi j hj => hc' i (hs hi) j (hs hj)) fun i hi j hj => hcc i (hs hi) j (hs hj)
    have e2 := h1 hA le_rfl c' c' s hcard (fun i hi j hj => hc' i (hs hi) j (hs hj))
      (fun i hi j hj => hc' i (hs hi) j (hs hj)) fun i _ j _ => by rw [sub_self, pairNorm_zero]
    exact ⟨e1.1, e2.1, e1.2⟩
  exact h2 hA hη _ _ _ _ Finset.univ (by simp) (fun S _ => (hw _ (hmono S)).1)
    (fun S _ => (hw _ ((labsD_subset l S).trans (hmono S))).1)
    (fun S _ => (hw _ ((labsD_subset l S).trans (hmono S))).2.1)
    (fun S _ => (hw _ (hmono S)).2.2)
    fun S _ => (hw _ ((labsD_subset l S).trans (hmono S))).2.2

/-- Lipschitz bound of the connected part, for pair values given on the letters. -/
theorem conn_lipschitz (r N : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    ∃ K' : ℝ, 1 ≤ K' ∧ ∀ {A η : ℝ}, 0 ≤ A → 0 ≤ η → ∀ {X : Type} (l : Fin (r + 1) → List X)
      (C C' : X → X → RPair), ∑ t, (l t).length ≤ N →
      (∀ s t, ∀ x ∈ l s, ∀ y ∈ l t, pairNorm A (C x y) ≤ K) →
      (∀ s t, ∀ x ∈ l s, ∀ y ∈ l t, pairNorm A (C' x y) ≤ K) →
      (∀ s t, ∀ x ∈ l s, ∀ y ∈ l t, pairNorm A (C x y - C' x y) ≤ η) →
      pairNorm A (conn C l) ≤ K' ∧ pairNorm A (conn C l - conn C' l) ≤ K' * η := by
  obtain ⟨K', hK', h⟩ := conn_bounds r N hK
  refine ⟨K', hK', fun {A η} hA hη {X} l C C' hN hC hC' hCC => ?_⟩
  refine h hA hη l (pv C l) (pv C' l) hN ?_ ?_ ?_
  · intro p hp q hq
    obtain ⟨x, hx, y, hy, hxy⟩ := pv_eq C hp hq
    rw [hxy C]; exact hC _ _ x hx y hy
  · intro p hp q hq
    obtain ⟨x, hx, y, hy, hxy⟩ := pv_eq C hp hq
    rw [hxy C']; exact hC' _ _ x hx y hy
  · intro p hp q hq
    obtain ⟨x, hx, y, hy, hxy⟩ := pv_eq C hp hq
    rw [hxy C, hxy C']; exact hCC _ _ x hx y hy

/-- Among `r` numbers in `[0, D]` with maximum `D` there is a gap: one of the `r` equal parts of `[0, D]`
contains none of them in its interior. -/
lemma exists_gap {r : ℕ} (τ : Fin r → ℝ) {D : ℝ} (hD : 0 < D) {t₀ : Fin r} (h0 : τ t₀ = D) :
    ∃ k : Fin r, ∀ t, τ t ≤ k * (D / r) ∨ (k + 1) * (D / r) ≤ τ t := by
  by_contra hcon
  push Not at hcon
  choose f hf using hcon
  have hr : (0 : ℝ) < r := by exact_mod_cast t₀.pos
  have hq : 0 < D / r := by positivity
  have hinj : Function.Injective f := by
    intro k k' hkk
    have h1 := hf k
    have h2 := hf k'
    rw [hkk] at h1
    have e1 : ((k : ℕ) : ℝ) < k' + 1 := by
      have := h1.1.trans h2.2
      exact lt_of_mul_lt_mul_right this hq.le
    have e2 : ((k' : ℕ) : ℝ) < k + 1 := by
      have := h2.1.trans h1.2
      exact lt_of_mul_lt_mul_right this hq.le
    have e1' : (k : ℕ) < k' + 1 := by exact_mod_cast e1
    have e2' : (k' : ℕ) < k + 1 := by exact_mod_cast e2
    exact Fin.ext (by omega)
  obtain ⟨k, hk⟩ := Finite.surjective_of_injective hinj t₀
  have h1 := (hf k).2
  rw [hk, h0] at h1
  have h2 : ((k : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast k.isLt
  have h3 : (k + 1) * (D / r) ≤ r * (D / r) := mul_le_mul_of_nonneg_right h2 hq.le
  rw [mul_div_cancel₀ D hr.ne'] at h3
  linarith

/-- **Decay of the connected part.** `p t` is a center of the cluster `t` and `ρ t` bounds the distance of its
letters from the center. -/
theorem conn_decay (r N : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    ∃ K' : ℝ, 1 ≤ K' ∧ ∀ {A ε : ℝ}, 0 ≤ A → 0 ≤ ε → ∀ {X Q : Type} (pos : X → Q) (δ : Q → Q → ℝ),
      (∀ a b, 0 ≤ δ a b) → (∀ a, δ a a = 0) → (∀ a b, δ a b = δ b a) → (∀ a b c, δ a c ≤ δ a b + δ b c) →
      ∀ C : X → X → RPair, (∀ x y, pairNorm A (C x y) ≤ K * Real.exp (-ε * δ (pos x) (pos y))) →
      ∀ (l : Fin (r + 1) → List X) (p : Fin (r + 1) → Q) (ρ : Fin (r + 1) → ℝ),
      ∑ t, (l t).length ≤ N → (∀ t, 0 ≤ ρ t) → (∀ t, ∀ x ∈ l t, δ (pos x) (p t) ≤ ρ t) →
      pairNorm A (conn C l) ≤ K' * Real.exp (ε * ∑ t, ρ t) *
        Real.exp (-(ε / r ^ 2) * ∑ t : Fin r, δ (p t.succ) (p 0)) := by
  obtain ⟨K₁, hK₁, h1⟩ := conn_bounds r N hK
  refine ⟨K₁ * K, one_le_mul_of_one_le_of_one_le hK₁ hK,
    fun {A ε} hA hε {X Q} pos δ hδ0 hδ1 hδs hδt C hC l p ρ hN hρ hl => ?_⟩
  have hρs : 0 ≤ ∑ t, ρ t := Finset.sum_nonneg fun t _ => hρ t
  have hCK : ∀ x y, pairNorm A (C x y) ≤ K := fun x y => (hC x y).trans
    (mul_le_of_le_one_right (by linarith) (Real.exp_le_one_iff.mpr (by
      have := mul_nonneg hε (hδ0 (pos x) (pos y)); linarith)))
  have hpvK : ∀ a ∈ labsN l Finset.univ, ∀ b ∈ labsN l Finset.univ, pairNorm A (pv C l a b) ≤ K :=
    fun a ha b hb => by
      obtain ⟨x, _, y, _, hxy⟩ := pv_eq C ha hb
      rw [hxy C]; exact hCK x y
  have htriv : pairNorm A (conn C l) ≤ K₁ := (h1 hA le_rfl l (pv C l) (pv C l) hN hpvK hpvK
    fun a _ b _ => by rw [sub_self, pairNorm_zero]).1
  set τ : Fin r → ℝ := fun t => δ (p t.succ) (p 0) with hτ
  have hτ0 : ∀ t, 0 ≤ τ t := fun t => hδ0 _ _
  by_cases hzero : ∑ t, τ t = 0
  · rw [hzero, mul_zero, Real.exp_zero, mul_one]
    have e1 : 1 ≤ Real.exp (ε * ∑ t, ρ t) := Real.one_le_exp (mul_nonneg hε hρs)
    calc _ ≤ K₁ * 1 := by simpa using htriv
      _ ≤ (K₁ * K) * Real.exp (ε * ∑ t, ρ t) :=
        mul_le_mul (le_mul_of_one_le_right (by linarith) hK) e1 zero_le_one (by nlinarith)
  -- the largest distance
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hzero (by rw [h, Finset.sum_empty])
  obtain ⟨t₀, _, ht₀⟩ := Finset.exists_max_image Finset.univ τ hne
  set D := τ t₀ with hDdef
  have hr : (0 : ℝ) < r := by exact_mod_cast t₀.pos
  have hsumD : ∑ t, τ t ≤ r * D := by
    calc ∑ t, τ t ≤ ∑ _t : Fin r, D := Finset.sum_le_sum fun t ht => ht₀ t ht
      _ = r * D := by simp
  have hD : 0 < D := by
    rcases (hτ0 t₀).lt_or_eq with h | h
    · exact h
    · refine (hzero (le_antisymm (hsumD.trans ?_) (Finset.sum_nonneg fun t _ => hτ0 t))).elim
      rw [hDdef, ← h, mul_zero]
  obtain ⟨k, hk⟩ := exists_gap τ hD (t₀ := t₀) rfl
  have hq : 0 < D / r := by positivity
  -- delete the pair values across the gap
  let B : Finset (Fin r) := Finset.univ.filter fun t => (k + 1) * (D / r) ≤ τ t
  have hmemB : ∀ t, t ∈ B ↔ (k + 1) * (D / r) ≤ τ t := fun t => by simp [B]
  let side : Lbl r → Prop := fun a => ∃ t ∈ B, (ofLex a).1 = t.succ
  classical
  let c' : Lbl r → Lbl r → RPair := fun a b => if (side a ↔ side b) then pv C l a b else 0
  have hc'K : ∀ a ∈ labsN l Finset.univ, ∀ b ∈ labsN l Finset.univ, pairNorm A (c' a b) ≤ K :=
    fun a ha b hb => by
      by_cases h : side a ↔ side b
      · simp only [c', h]; simpa using hpvK a ha b hb
      · simp only [c', h]; simpa using (by linarith : (0 : ℝ) ≤ K)
  -- distance across the gap
  have hcross : ∀ a b : Lbl r, side b → ¬ side a → ∀ x ∈ l (ofLex a).1, ∀ y ∈ l (ofLex b).1,
      D / r - ∑ t, ρ t ≤ δ (pos x) (pos y) := by
    intro a b hb ha x hx y hy
    obtain ⟨t, htB, hbt⟩ := hb
    have h3 : δ (p (ofLex a).1) (p 0) ≤ k * (D / r) := by
      rcases Fin.eq_zero_or_eq_succ (ofLex a).1 with h | ⟨s, h⟩
      · rw [h, hδ1]; positivity
      · rw [h]
        rcases hk s with h6 | h6
        · exact h6
        · exact (ha ⟨s, (hmemB s).mpr h6, h⟩).elim
    have h4 : (k + 1) * (D / r) ≤ δ (p (ofLex b).1) (p 0) := by rw [hbt]; exact (hmemB t).mp htB
    have hab : (ofLex a).1 ≠ (ofLex b).1 := fun h => ha ⟨t, htB, h.trans hbt⟩
    have h5 : ρ (ofLex a).1 + ρ (ofLex b).1 ≤ ∑ t, ρ t := by
      rw [← Finset.sum_pair hab]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ => hρ t
    have h6 := hl _ x hx
    have h7 := hl _ y hy
    have t1 := hδt (p (ofLex b).1) (pos y) (p 0)
    have t2 := hδt (pos y) (pos x) (p 0)
    have t3 := hδt (pos x) (p (ofLex a).1) (p 0)
    rw [hδs (p (ofLex b).1) (pos y)] at t1
    rw [hδs (pos y) (pos x)] at t2
    linarith
  set η : ℝ := K * Real.exp (-ε * (D / r - ∑ t, ρ t)) with hη
  have hη0 : 0 ≤ η := by positivity
  have hdiff : ∀ a ∈ labsN l Finset.univ, ∀ b ∈ labsN l Finset.univ,
      pairNorm A (pv C l a b - c' a b) ≤ η := fun a ha b hb => by
    by_cases h : side a ↔ side b
    · simp only [c', h, if_true, sub_self, pairNorm_zero]; exact hη0
    · simp only [c', h, if_false, sub_zero]
      obtain ⟨x, hx, y, hy, hxy⟩ := pv_eq C ha hb
      rw [hxy C]
      refine (hC x y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith))
      have h8 : D / r - ∑ t, ρ t ≤ δ (pos x) (pos y) := by
        by_cases hsb : side b
        · exact hcross a b hsb (fun hsa => h ⟨fun _ => hsb, fun _ => hsa⟩) x hx y hy
        · have hsa : side a := by
            by_contra hsa
            exact h ⟨fun h' => (hsa h').elim, fun h' => (hsb h').elim⟩
          rw [hδs]; exact hcross b a hsa hsb y hy x hx
      nlinarith
  -- without these values the connected part vanishes
  have hvanish : ursell (fun S => wick c' (labsN l S)) (fun S => wick c' (labsD l S)) Finset.univ = 0 := by
    have hsideD : ∀ S : Finset (Fin r), ∀ a ∈ labsD l (S ∩ B), side a := fun S a ha => by
      obtain ⟨t, ht, h, _⟩ := mem_labsD.mp ha
      exact ⟨t, (Finset.mem_inter.mp ht).2, h⟩
    have hsideN : ∀ S : Finset (Fin r), ∀ a ∈ labsN l (S \ B), ¬ side a := fun S a ha => by
      rintro ⟨t, ht, h⟩
      rcases mem_labsN.mp ha with ⟨h', _⟩ | ⟨s, hs, h', _⟩
      · rw [h] at h'; exact Fin.succ_ne_zero t h'
      · rw [h] at h'
        have := Fin.succ_injective _ h'
        exact (Finset.mem_sdiff.mp hs).2 (this ▸ ht)
    have hzero1 : ∀ a b, ¬ side a → side b → c' a b = 0 ∧ c' b a = 0 := fun a b ha hb => by
      constructor
      · simp only [c']; rw [if_neg (fun h => ha (h.mpr hb))]
      · simp only [c']; rw [if_neg (fun h => ha (h.mp hb))]
    have hunionD : ∀ S : Finset (Fin r), labsD l S = labsD l (S \ B) ∪ labsD l (S ∩ B) := fun S => by
      unfold labsD
      rw [← Finset.union_biUnion, Finset.sdiff_union_inter]
    refine ursell_eq_zero_of_split (by rw [labsD_empty, wick_empty]) B (fun S _ => ?_) (fun S _ => ?_)
      ⟨t₀, Finset.mem_inter.mpr ⟨Finset.mem_univ _, (hmemB t₀).mpr ?_⟩⟩
    · have hu : labsN l S = labsN l (S \ B) ∪ labsD l (S ∩ B) := by
        unfold labsN; rw [hunionD S, Finset.union_assoc]
      rw [hu]
      exact wick_union (Finset.disjoint_left.mpr fun a h1 h2 => hsideN S a h1 (hsideD S a h2))
        (fun a ha b hb => (hzero1 a b (hsideN S a ha) (hsideD S b hb)).1)
        fun a ha b hb => (hzero1 b a (hsideN S b hb) (hsideD S a ha)).2
    · have hN' : ∀ a ∈ labsD l (S \ B), ¬ side a := fun a ha => hsideN S a (labsD_subset l _ ha)
      rw [hunionD S]
      exact wick_union (Finset.disjoint_left.mpr fun a h1 h2 => hN' a h1 (hsideD S a h2))
        (fun a ha b hb => (hzero1 a b (hN' a ha) (hsideD S b hb)).1)
        fun a ha b hb => (hzero1 b a (hN' b hb) (hsideD S a ha)).2
    · have h2 : ((k : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast k.isLt
      calc (k + 1) * (D / r) ≤ r * (D / r) := mul_le_mul_of_nonneg_right h2 hq.le
        _ = D := mul_div_cancel₀ D hr.ne'
  have hmain := (h1 hA hη0 l (pv C l) c' hN hpvK hc'K hdiff).2
  simp only [hvanish, sub_zero] at hmain
  refine hmain.trans ?_
  have hexp : Real.exp (-ε * (D / r - ∑ t, ρ t)) ≤
      Real.exp (ε * ∑ t, ρ t) * Real.exp (-(ε / r ^ 2) * ∑ t, τ t) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h9 : (ε / r ^ 2) * ∑ t, τ t ≤ (ε / r ^ 2) * (r * D) :=
      mul_le_mul_of_nonneg_left hsumD (by positivity)
    have h10 : (ε / r ^ 2) * (r * D) = ε * (D / r) := by field_simp
    rw [h10] at h9
    linarith
  calc K₁ * η = (K₁ * K) * Real.exp (-ε * (D / r - ∑ t, ρ t)) := by rw [hη]; ring
    _ ≤ (K₁ * K) * (Real.exp (ε * ∑ t, ρ t) * Real.exp (-(ε / r ^ 2) * ∑ t, τ t)) :=
        mul_le_mul_of_nonneg_left hexp (by nlinarith)
    _ = _ := by ring

end PCMMassGap
