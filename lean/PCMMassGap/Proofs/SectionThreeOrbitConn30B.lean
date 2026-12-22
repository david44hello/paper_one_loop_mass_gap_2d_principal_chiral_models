-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitDecay30B
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib

/-!
# Section 3, the canonical orbit: which contractions vanish

A contraction with an odd number of letters is zero. A connected contraction of `r + 1` monomials with fewer than `2 r`
letters is zero, because a connected graph on `r + 1` vertices has at least `r` edges.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

/-- Scaling of the factors of a connected part. -/
lemma ursell_scale {τ : Type} [DecidableEq τ] (N D : Finset τ → ℝ) (a : ℝ) (c : τ → ℝ) (S : Finset τ) :
    ursell (fun T => a * (∏ t ∈ T, c t) * N T) (fun T => (∏ t ∈ T, c t) * D T) S =
      a * (∏ t ∈ S, c t) * ursell N D S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rw [ursell_eq, ursell_eq N D S, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTS := Finset.mem_ssubsets.mp hT
    rw [ih T hTS, ← Finset.prod_sdiff hTS.subset]
    ring

section Parity

variable {R : Type} [CommRing R]

lemma wick_odd {I : Type} [LinearOrder I] (c : I → I → R) {s : Finset I} (hs : s.card % 2 = 1) :
    wick c s = 0 := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    subst hn
    rcases s.eq_empty_or_nonempty with rfl | h
    · simp at hs
    · rw [wick_eq c h]
      refine Finset.sum_eq_zero fun j hj => ?_
      have h1 : ((s.erase (s.min' h)).erase j).card = s.card - 2 := by
        rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (s.min'_mem h)]; omega
      have h2 : 2 ≤ s.card := by
        have := Finset.card_pos.mpr ⟨j, hj⟩
        rw [Finset.card_erase_of_mem (s.min'_mem h)] at this; omega
      rw [ih _ (card_erase_erase_lt h j) (by rw [h1]; omega) rfl, mul_zero]

variable {r : ℕ} {X : Type}

lemma card_lab (l : Fin (r + 1) → List X) (t : Fin (r + 1)) : (lab l t).card = (l t).length := by
  unfold lab
  rw [Finset.card_image_of_injective _ fun a b h => by simpa using h, Finset.card_range]

lemma lab_disjoint (l : Fin (r + 1) → List X) {s t : Fin (r + 1)} (h : s ≠ t) :
    Disjoint (lab l s) (lab l t) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  exact h ((mem_lab.mp hp).1.symm.trans (mem_lab.mp hq).1)

lemma card_labsD (l : Fin (r + 1) → List X) (S : Finset (Fin r)) :
    (labsD l S).card = ∑ t ∈ S, (l t.succ).length := by
  unfold labsD
  rw [Finset.card_biUnion fun s _ t _ h => lab_disjoint l fun e => h (Fin.succ_injective _ e)]
  exact Finset.sum_congr rfl fun t _ => card_lab l _

lemma card_labsN (l : Fin (r + 1) → List X) (S : Finset (Fin r)) :
    (labsN l S).card = (l 0).length + ∑ t ∈ S, (l t.succ).length := by
  unfold labsN
  rw [Finset.card_union_of_disjoint, card_lab, card_labsD]
  rw [Finset.disjoint_left]
  intro p hp hq
  obtain ⟨t, _, ht, _⟩ := mem_labsD.mp hq
  exact (Fin.succ_ne_zero t) (ht.symm.trans (mem_lab.mp hp).1)

/-- **Odd contractions vanish.** -/
theorem conn_odd (C : X → X → ℝ) (l : Fin (r + 1) → List X) (h : (∑ t, (l t).length) % 2 = 1) :
    conn C l = 0 := by
  have hsgn : ∀ n : ℕ, ∀ x : ℝ, (n % 2 = 1 → x = 0) → (-1 : ℝ) ^ n * x = x := fun n x hx => by
    rcases Nat.even_or_odd n with he | ho
    · rw [he.neg_one_pow, one_mul]
    · rw [hx (Nat.odd_iff.mp ho), mul_zero]
  have h1 := ursell_scale (fun S => wick (pv C l) (labsN l S)) (fun S => wick (pv C l) (labsD l S))
    ((-1) ^ (l 0).length) (fun t : Fin r => (-1) ^ (l t.succ).length) Finset.univ
  have h2 : ursell (fun T => (-1 : ℝ) ^ (l 0).length * (∏ t ∈ T, (-1 : ℝ) ^ (l t.succ).length) *
      wick (pv C l) (labsN l T)) (fun T => (∏ t ∈ T, (-1 : ℝ) ^ (l t.succ).length) *
        wick (pv C l) (labsD l T)) Finset.univ = conn C l := by
    unfold conn
    refine ursell_congr (fun T _ => ?_) fun T _ => ?_
    · rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
      exact hsgn _ _ fun ho => wick_odd _ (by rw [card_labsN]; exact ho)
    · rw [Finset.prod_pow_eq_pow_sum]
      exact hsgn _ _ fun ho => wick_odd _ (by rw [card_labsD]; exact ho)
  rw [h2, Finset.prod_pow_eq_pow_sum, ← pow_add, ← Fin.sum_univ_succ (fun t => (l t).length),
    (Nat.odd_iff.mpr h).neg_one_pow] at h1
  change conn C l = -1 * conn C l at h1
  linarith

end Parity

/-! ### Few letters -/

section Few

open MvPolynomial

variable {R : Type} [CommRing R] {E : Type} [DecidableEq E]

/-- Keep only the variables in `F`. -/
noncomputable def keepVars (R : Type) [CommRing R] (F : Finset E) : MvPolynomial E R →ₐ[R] MvPolynomial E R :=
  aeval fun e => if e ∈ F then X e else 0

lemma keepVars_monomial (F : Finset E) (n : E →₀ ℕ) (a : R) :
    keepVars R F (monomial n a) = if n.support ⊆ F then monomial n a else 0 := by
  unfold keepVars
  rw [aeval_monomial]
  split_ifs with h
  · rw [monomial_eq]
    congr 1
    refine Finsupp.prod_congr fun e he => ?_
    rw [ite_eq_left (h he)]
  · obtain ⟨e, he, heF⟩ := Finset.not_subset.mp h
    rw [Finsupp.prod, Finset.prod_eq_zero he, mul_zero]
    rw [ite_eq_right heF, zero_pow (Finsupp.mem_support_iff.mp he)]

lemma coeff_keepVars (F : Finset E) (p : MvPolynomial E R) (m : E →₀ ℕ) (hm : m.support ⊆ F) :
    (keepVars R F p).coeff m = p.coeff m := by
  induction p using MvPolynomial.induction_on' with
  | monomial n a =>
    rw [keepVars_monomial]
    split_ifs with h
    · rfl
    · have hne : n ≠ m := by rintro rfl; exact h hm
      rw [show (0 : MvPolynomial E R).coeff m = 0 from rfl, coeff_monomial, ite_eq_right hne]
  | add p q hp hq =>
    rw [map_add]
    change (keepVars R F p).coeff m + (keepVars R F q).coeff m = p.coeff m + q.coeff m
    rw [hp, hq]

/-- A polynomial of total degree at most `d` that vanishes on all choices of `d` variables is zero. -/
lemma eq_zero_of_keepVars {p : MvPolynomial E R} {d : ℕ} (hd : p.totalDegree ≤ d)
    (h : ∀ F : Finset E, F.card ≤ d → keepVars R F p = 0) : p = 0 := by
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [show (0 : MvPolynomial E R).coeff m = 0 from rfl]
  by_contra hne
  have hm : m ∈ p.support := mem_support_iff.mpr hne
  have h1 : m.support.card ≤ d := by
    have h2 := le_totalDegree hm
    have h3 : m.support.card ≤ m.sum fun _ e => e := by
      rw [Finsupp.sum, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun e he => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp he)
    omega
  have h4 := coeff_keepVars m.support p m subset_rfl
  rw [h _ h1, show (0 : MvPolynomial E R).coeff m = 0 from rfl] at h4
  exact hne h4.symm

/-- Degree of a Gaussian moment with pair values of degree one. -/
lemma wick_totalDegree {I : Type} [LinearOrder I] {c : I → I → MvPolynomial E R}
    (hc : ∀ i j, (c i j).totalDegree ≤ 1) (s : Finset I) : (wick c s).totalDegree ≤ s.card / 2 := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    subst hn
    rcases s.eq_empty_or_nonempty with rfl | h
    · rw [wick_empty]; simp
    · rw [wick_eq c h]
      refine totalDegree_finsetSum_le fun j hj => ?_
      have h1 : ((s.erase (s.min' h)).erase j).card = s.card - 2 := by
        rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (s.min'_mem h)]; omega
      have h2 : 2 ≤ s.card := by
        have := Finset.card_pos.mpr ⟨j, hj⟩
        rw [Finset.card_erase_of_mem (s.min'_mem h)] at this; omega
      have h3 := ih _ (card_erase_erase_lt h j) _ rfl
      have h4 := totalDegree_mul (c (s.min' h) j) (wick c ((s.erase (s.min' h)).erase j))
      have h5 := hc (s.min' h) j
      rw [h1] at h3
      omega

variable {r : ℕ} {X₀ : Type}

/-- Pair values that remember the monomials of the two letters. -/
noncomputable def pvT (C₀ : X₀ → X₀ → R) (l : Fin (r + 1) → List X₀) (p q : Lbl r) :
    MvPolynomial (Fin (r + 1) × Fin (r + 1)) R :=
  X ((ofLex p).1, (ofLex q).1) * C (pv C₀ l p q)

lemma pvT_degree (C₀ : X₀ → X₀ → R) (l : Fin (r + 1) → List X₀) (p q : Lbl r) :
    (pvT C₀ l p q).totalDegree ≤ 1 := by
  unfold pvT
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, add_zero]
  exact (totalDegree_monomial_le _ _).trans (by simp)

lemma ursellT_degree (C₀ : X₀ → X₀ → R) (l : Fin (r + 1) → List X₀) (S : Finset (Fin r)) :
    (ursell (fun T => wick (pvT C₀ l) (labsN l T)) (fun T => wick (pvT C₀ l) (labsD l T)) S).totalDegree ≤
      (labsN l S).card / 2 := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rw [ursell_eq]
    refine (totalDegree_sub _ _).trans (max_le (wick_totalDegree (pvT_degree C₀ l) _) ?_)
    refine totalDegree_finsetSum_le fun T hT => ?_
    have hTS := Finset.mem_ssubsets.mp hT
    refine (totalDegree_mul _ _).trans ?_
    have h1 := ih T hTS
    have h2 := wick_totalDegree (pvT_degree C₀ l) (labsD l (S \ T))
    have h3 : (labsN l T).card + (labsD l (S \ T)).card = (labsN l S).card := by
      rw [card_labsN, card_labsN, card_labsD, add_assoc, add_comm (∑ t ∈ T, _), Finset.sum_sdiff hTS.subset]
    omega

/-- Few edges leave a vertex that is not connected to the first one. -/
lemma exists_split {F : Finset (Fin (r + 1) × Fin (r + 1))} (hF : F.card < r) :
    ∃ B : Finset (Fin r), B.Nonempty ∧ ∀ s t : Fin (r + 1), (s, t) ∈ F →
      ((∃ b ∈ B, s = b.succ) ↔ ∃ b ∈ B, t = b.succ) := by
  classical
  let G : SimpleGraph (Fin (r + 1)) := SimpleGraph.fromRel fun s t => (s, t) ∈ F
  have hcard : G.edgeFinset.card ≤ F.card := by
    refine (Finset.card_le_card (t := F.image fun e => s(e.1, e.2)) fun e he => ?_).trans Finset.card_image_le
    induction e with
    | _ s t =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj] at he
      rcases he.2 with h | h
      · exact Finset.mem_image.mpr ⟨(s, t), h, rfl⟩
      · exact Finset.mem_image.mpr ⟨(t, s), h, Sym2.eq_swap⟩
  have hnc : ¬G.Connected := fun h => by
    have h1 := h.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card,
      ← SimpleGraph.edgeFinset_card] at h1
    omega
  have hex : ∃ t, ¬G.Reachable 0 t := by
    by_contra hall
    push Not at hall
    exact hnc ⟨fun s t => (hall s).symm.trans (hall t)⟩
  let B : Finset (Fin r) := Finset.univ.filter fun b => ¬G.Reachable 0 b.succ
  have hB : ∀ t : Fin (r + 1), (∃ b ∈ B, t = b.succ) ↔ ¬G.Reachable 0 t := fun t => by
    constructor
    · rintro ⟨b, hb, rfl⟩; exact (Finset.mem_filter.mp hb).2
    · intro ht
      have ht0 : t ≠ 0 := fun h => ht (h ▸ SimpleGraph.Reachable.refl _)
      obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.mpr ht0
      exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩
  obtain ⟨t, ht⟩ := hex
  refine ⟨B, ?_, fun s t hst => ?_⟩
  · obtain ⟨b, hb, _⟩ := (hB t).mpr ht; exact ⟨b, hb⟩
  · rw [hB, hB, not_iff_not]
    by_cases hst' : s = t
    · rw [hst']
    · have hadj : G.Adj s t := by rw [SimpleGraph.fromRel_adj]; exact ⟨hst', Or.inl hst⟩
      exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.reachable.symm⟩

/-- **A connected contraction needs enough letters.** -/
theorem conn_eq_zero_of_few (C₀ : X₀ → X₀ → R) (l : Fin (r + 1) → List X₀)
    (h : ∑ t, (l t).length < 2 * r) : conn C₀ l = 0 := by
  classical
  -- the contraction with marked pair values
  set Φ := ursell (fun T => wick (pvT C₀ l) (labsN l T)) (fun T => wick (pvT C₀ l) (labsD l T))
    (Finset.univ : Finset (Fin r)) with hΦ
  have hcard : (labsN l (Finset.univ : Finset (Fin r))).card / 2 < r := by
    rw [card_labsN, ← Fin.sum_univ_succ (fun t => (l t).length)]; omega
  have hzero : Φ = 0 := by
    refine eq_zero_of_keepVars (ursellT_degree C₀ l Finset.univ) fun F hF => ?_
    obtain ⟨B, hBne, hB⟩ := exists_split (F := F) (lt_of_le_of_lt hF hcard)
    set c : Lbl r → Lbl r → MvPolynomial (Fin (r + 1) × Fin (r + 1)) R := fun p q =>
      keepVars R F (pvT C₀ l p q) with hc
    have hc0 : ∀ p q : Lbl r, ¬((∃ b ∈ B, (ofLex p).1 = b.succ) ↔ ∃ b ∈ B, (ofLex q).1 = b.succ) →
        c p q = 0 := fun p q hpq => by
      have hnot : ((ofLex p).1, (ofLex q).1) ∉ F := fun h => hpq (hB _ _ h)
      simp only [hc]
      unfold pvT keepVars
      rw [map_mul, aeval_X, ite_eq_right hnot, zero_mul]
    have hmap : keepVars R F Φ = ursell (fun T => wick c (labsN l T)) (fun T => wick c (labsD l T))
        (Finset.univ : Finset (Fin r)) := by
      rw [hΦ]
      have h1 := map_ursell (keepVars R F).toRingHom (fun T : Finset (Fin r) => wick (pvT C₀ l) (labsN l T))
        (fun T => wick (pvT C₀ l) (labsD l T)) Finset.univ
      refine h1.trans (ursell_congr (fun T _ => ?_) fun T _ => ?_)
      · exact map_wick (keepVars R F).toRingHom _ _
      · exact map_wick (keepVars R F).toRingHom _ _
    rw [hmap]
    have hin : ∀ {T : Finset (Fin r)} {p : Lbl r}, p ∈ labsD l (T ∩ B) → ∃ b ∈ B, (ofLex p).1 = b.succ :=
      fun {T p} hp => by
        obtain ⟨t, ht, h1, _⟩ := mem_labsD.mp hp
        exact ⟨t, (Finset.mem_inter.mp ht).2, h1⟩
    have hout : ∀ {T : Finset (Fin r)} {p : Lbl r}, p ∈ labsN l (T \ B) → ¬∃ b ∈ B, (ofLex p).1 = b.succ := by
      rintro T p hp ⟨b, hb, hpb⟩
      rcases mem_labsN.mp hp with ⟨h1, _⟩ | ⟨t, ht, h1, _⟩
      · exact (Fin.succ_ne_zero b) (hpb.symm.trans h1)
      · have := Fin.succ_injective _ (hpb.symm.trans h1)
        exact (Finset.mem_sdiff.mp ht).2 (this ▸ hb)
    have hD0 : labsD l (∅ : Finset (Fin r)) = ∅ := labsD_empty l
    have hunD : ∀ T : Finset (Fin r), labsD l T = labsD l (T \ B) ∪ labsD l (T ∩ B) := fun T => by
      unfold labsD
      rw [← Finset.union_biUnion, Finset.sdiff_union_inter]
    have hdis : ∀ T : Finset (Fin r), Disjoint (labsN l (T \ B)) (labsD l (T ∩ B)) := fun T => by
      rw [Finset.disjoint_left]; exact fun p hp hq => hout hp (hin hq)
    refine ursell_eq_zero_of_split (by rw [hD0, wick_empty]) B (fun T _ => ?_) (fun T _ => ?_)
      (by rwa [Finset.univ_inter])
    · have h1 : labsN l T = labsN l (T \ B) ∪ labsD l (T ∩ B) := by
        unfold labsN; rw [hunD T, Finset.union_assoc]
      rw [h1]
      exact wick_union (hdis T) (fun p hp q hq => hc0 p q fun e => hout hp (e.mpr (hin hq)))
        fun p hp q hq => hc0 p q fun e => hout hq (e.mp (hin hp))
    · rw [hunD T]
      have hsub := labsD_subset l (T \ B)
      exact wick_union ((hdis T).mono_left hsub)
        (fun p hp q hq => hc0 p q fun e => hout (hsub hp) (e.mpr (hin hq)))
        fun p hp q hq => hc0 p q fun e => hout (hsub hq) (e.mp (hin hp))
  -- all marks equal to one
  have hmap : (aeval fun _ => (1 : R) : MvPolynomial (Fin (r + 1) × Fin (r + 1)) R →ₐ[R] R) Φ = conn C₀ l := by
    rw [hΦ]
    unfold conn
    have h1 := map_ursell (aeval fun _ => (1 : R) : MvPolynomial (Fin (r + 1) × Fin (r + 1)) R →ₐ[R] R).toRingHom
      (fun T : Finset (Fin r) => wick (pvT C₀ l) (labsN l T)) (fun T => wick (pvT C₀ l) (labsD l T)) Finset.univ
    have h2 : ∀ p q, (aeval fun _ => (1 : R) : MvPolynomial (Fin (r + 1) × Fin (r + 1)) R →ₐ[R] R).toRingHom
        (pvT C₀ l p q) = pv C₀ l p q := fun p q => by
      unfold pvT
      change aeval _ (_ * _) = _
      rw [map_mul, aeval_X, one_mul, aeval_C]; rfl
    refine h1.trans (ursell_congr (fun T _ => ?_) fun T _ => ?_)
    · rw [map_wick]; simp only [h2]
    · rw [map_wick]; simp only [h2]
  rw [← hmap, hzero, map_zero]

end Few

end PCMMassGap
