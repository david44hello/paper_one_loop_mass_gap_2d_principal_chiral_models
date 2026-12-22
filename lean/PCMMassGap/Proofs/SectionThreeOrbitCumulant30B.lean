-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitCalc30B
public import Mathlib.Data.Finset.Max
import Mathlib

/-!
# Section 3, the canonical orbit: Wick moments and connected expectations

* `wick c s`: the sum over all pairings of the finite set `s` of labels of the products of the pair values
  `c i j`. For a centered Gaussian vector it is the mean of the product of its components.
* `ursell N D S`: the connected part of the moment functions `N` (with the anchored factor) and `D`
  (without it). It is defined by `N S = ∑_{T ⊆ S} ursell T * D (S \ T)`, which is the expansion of a
  quotient of two generating functions.
* If the labels split into two groups without pair values between them, the connected part vanishes
  (`ursell_eq_zero_of_split`). Together with the Lipschitz bounds `ursell_bounds` and `wick_bounds` this
  gives the exponential decay of connected contractions.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

/-! ### 1. Wick moments -/

section Wick

variable {I R : Type} [LinearOrder I] [CommRing R]

/-- Sum over the pairings of `s`: the smallest label is paired with every other one. -/
noncomputable def wick (c : I → I → R) (s : Finset I) : R :=
  if h : s.Nonempty then
    ∑ j ∈ (s.erase (s.min' h)).attach, c (s.min' h) j * wick c ((s.erase (s.min' h)).erase j)
  else 1
termination_by s.card
decreasing_by
  have h1 : (s.erase (s.min' h)).card < s.card := Finset.card_erase_lt_of_mem (s.min'_mem h)
  exact (Finset.card_le_card (Finset.erase_subset _ _)).trans_lt h1

lemma wick_empty (c : I → I → R) : wick c ∅ = 1 := by
  rw [wick]; simp

lemma wick_eq (c : I → I → R) {s : Finset I} (h : s.Nonempty) :
    wick c s = ∑ j ∈ s.erase (s.min' h), c (s.min' h) j * wick c ((s.erase (s.min' h)).erase j) := by
  rw [wick, dite_eq_left h]
  exact Finset.sum_attach (s.erase (s.min' h)) fun j =>
    c (s.min' h) j * wick c ((s.erase (s.min' h)).erase j)

lemma card_erase_erase_lt {s : Finset I} (h : s.Nonempty) (j : I) :
    ((s.erase (s.min' h)).erase j).card < s.card :=
  (Finset.card_le_card (Finset.erase_subset _ _)).trans_lt
    (Finset.card_erase_lt_of_mem (s.min'_mem h))

/-- The moment depends only on the pair values inside the set. -/
lemma wick_congr {c c' : I → I → R} {s : Finset I} (h : ∀ i ∈ s, ∀ j ∈ s, c i j = c' i j) :
    wick c s = wick c' s := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    subst hn
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [wick_empty, wick_empty]
    · rw [wick_eq c hs, wick_eq c' hs]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [h _ (s.min'_mem hs) j (Finset.mem_of_mem_erase hj),
        ih _ (card_erase_erase_lt hs j) (fun i hi k hk =>
          h i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)) k
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))) rfl]

/-- Moments commute with ring homomorphisms. -/
lemma map_wick {R' : Type} [CommRing R'] (φ : R →+* R') (c : I → I → R) (s : Finset I) :
    φ (wick c s) = wick (fun i j => φ (c i j)) s := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    subst hn
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [wick_empty, wick_empty, map_one]
    · rw [wick_eq c hs, wick_eq _ hs, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, ih _ (card_erase_erase_lt hs j) _ rfl]

private lemma wick_union_aux {c : I → I → R} (n : ℕ) :
    ∀ {s t : Finset I}, (s ∪ t).card = n → Disjoint s t →
      (∀ i ∈ s, ∀ j ∈ t, c i j = 0) → (∀ i ∈ t, ∀ j ∈ s, c i j = 0) →
      wick c (s ∪ t) = wick c s * wick c t := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s t hn hst h1 h2
    rcases (s ∪ t).eq_empty_or_nonempty with he | hne
    · obtain ⟨rfl, rfl⟩ := Finset.union_eq_empty.mp he
      rw [Finset.union_empty, wick_empty, mul_one]
    -- by symmetry the smallest label is in `s`
    have key : ∀ {s t : Finset I}, (s ∪ t).card = n → Disjoint s t →
        (∀ i ∈ s, ∀ j ∈ t, c i j = 0) → (∀ i ∈ t, ∀ j ∈ s, c i j = 0) →
        ∀ hne : (s ∪ t).Nonempty, (s ∪ t).min' hne ∈ s →
        wick c (s ∪ t) = wick c s * wick c t := by
      intro s t hn hst h1 h2 hne hmin
      have hs : s.Nonempty := ⟨_, hmin⟩
      have hm : (s ∪ t).min' hne = s.min' hs :=
        le_antisymm ((s ∪ t).min'_le _ (Finset.mem_union_left _ (s.min'_mem hs))) (s.min'_le _ hmin)
      have hmt : s.min' hs ∉ t := fun h => Finset.disjoint_left.mp hst (s.min'_mem hs) h
      rw [wick_eq c hne, wick_eq c hs, hm, Finset.sum_mul]
      have herase : (s ∪ t).erase (s.min' hs) = s.erase (s.min' hs) ∪ t := by
        rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hmt]
      have hdisj : Disjoint (s.erase (s.min' hs)) t :=
        Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hst
      rw [herase, Finset.sum_union hdisj, Finset.sum_eq_zero (s := t) (fun j hj => by
        rw [h1 _ (s.min'_mem hs) j hj, zero_mul]), add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjt : j ∉ t := fun h => Finset.disjoint_left.mp hdisj hj h
      have hu : (s.erase (s.min' hs) ∪ t).erase j = (s.erase (s.min' hs)).erase j ∪ t := by
        rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hjt]
      have hsub : ∀ i ∈ (s.erase (s.min' hs)).erase j, i ∈ s := fun i hi =>
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)
      have hcard : ((s.erase (s.min' hs)).erase j ∪ t).card < n := by
        rw [← hu, ← herase, ← hm, ← hn]; exact card_erase_erase_lt hne j
      rw [hu, ih _ hcard rfl (Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdisj)
        (fun i hi k hk => h1 i (hsub i hi) k hk) (fun i hi k hk => h2 i hi k (hsub k hk)), mul_assoc]
    rcases Finset.mem_union.mp ((s ∪ t).min'_mem hne) with hmin | hmin
    · exact key hn hst h1 h2 hne hmin
    · have hne' : (t ∪ s).Nonempty := by rwa [Finset.union_comm]
      have hm' : (t ∪ s).min' hne' = (s ∪ t).min' hne := by congr 1; exact Finset.union_comm t s
      have := key (s := t) (t := s) (by rwa [Finset.union_comm]) hst.symm h2 h1 hne' (by rwa [hm'])
      rw [Finset.union_comm, this, mul_comm]

/-- The moment of two groups of labels without pair values between them is a product. -/
theorem wick_union {c : I → I → R} {s t : Finset I} (hst : Disjoint s t)
    (h1 : ∀ i ∈ s, ∀ j ∈ t, c i j = 0) (h2 : ∀ i ∈ t, ∀ j ∈ s, c i j = 0) :
    wick c (s ∪ t) = wick c s * wick c t := wick_union_aux _ rfl hst h1 h2

end Wick

/-- Size and Lipschitz bound of the moments in the pair norm. -/
theorem wick_bounds {I : Type} [LinearOrder I] (n : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    ∃ K' : ℝ, 1 ≤ K' ∧ ∀ {A η : ℝ}, 0 ≤ A → 0 ≤ η → ∀ (c c' : I → I → RPair) (s : Finset I),
      s.card ≤ n → (∀ i ∈ s, ∀ j ∈ s, pairNorm A (c i j) ≤ K) →
      (∀ i ∈ s, ∀ j ∈ s, pairNorm A (c' i j) ≤ K) →
      (∀ i ∈ s, ∀ j ∈ s, pairNorm A (c i j - c' i j) ≤ η) →
      pairNorm A (wick c s) ≤ K' ∧ pairNorm A (wick c s - wick c' s) ≤ K' * η := by
  induction n with
  | zero =>
    refine ⟨1, le_rfl, fun hA hη c c' s hs _ _ _ => ?_⟩
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hs), wick_empty, wick_empty, sub_self, pairNorm_one,
      pairNorm_zero]
    exact ⟨le_rfl, by simpa using hη⟩
  | succ n ih =>
    obtain ⟨K₁, hK₁, h1⟩ := ih
    refine ⟨(n + 1) * (2 * K * K₁), ?_, fun {A η} hA hη c c' s hs hc hc' hcc => ?_⟩
    · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith [mul_le_mul hK hK₁ zero_le_one (by linarith)]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hKK : 1 ≤ K * K₁ := one_le_mul_of_one_le_of_one_le hK hK₁
    rcases s.eq_empty_or_nonempty with rfl | hne
    · rw [wick_empty, wick_empty, sub_self, pairNorm_one, pairNorm_zero]
      exact ⟨by nlinarith, by positivity⟩
    set i₀ := s.min' hne
    have hi₀ : i₀ ∈ s := s.min'_mem hne
    have hsub : ∀ j, ∀ i ∈ (s.erase i₀).erase j, i ∈ s := fun j i hi =>
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)
    have hcard : ∀ j, ((s.erase i₀).erase j).card ≤ n := fun j => by
      have h3 : ((s.erase i₀).erase j).card < s.card := card_erase_erase_lt hne j
      omega
    have hcount : ((s.erase i₀).card : ℝ) ≤ n + 1 := by
      have : (s.erase i₀).card ≤ n + 1 := (Finset.card_le_card (Finset.erase_subset _ _)).trans hs
      exact_mod_cast this
    have hrec := fun j => h1 hA hη c c' ((s.erase i₀).erase j) (hcard j)
      (fun i hi k hk => hc i (hsub j i hi) k (hsub j k hk))
      (fun i hi k hk => hc' i (hsub j i hi) k (hsub j k hk))
      (fun i hi k hk => hcc i (hsub j i hi) k (hsub j k hk))
    rw [wick_eq c hne, wick_eq c' hne, ← Finset.sum_sub_distrib]
    constructor
    · refine (pairNorm_sum_le hA _ _).trans ?_
      calc ∑ j ∈ s.erase i₀, pairNorm A (c i₀ j * wick c ((s.erase i₀).erase j))
          ≤ ∑ _j ∈ s.erase i₀, 2 * K * K₁ := Finset.sum_le_sum fun j hj => by
            calc _ ≤ pairNorm A (c i₀ j) * pairNorm A (wick c ((s.erase i₀).erase j)) :=
                  pairNorm_mul_le hA _ _
              _ ≤ K * K₁ := mul_le_mul (hc _ hi₀ j (Finset.mem_of_mem_erase hj)) (hrec j).1
                  (pairNorm_nonneg hA _) (by linarith)
              _ ≤ _ := by nlinarith
        _ = (s.erase i₀).card * (2 * K * K₁) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hcount (by nlinarith)
    · refine (pairNorm_sum_le hA _ _).trans ?_
      calc ∑ j ∈ s.erase i₀, pairNorm A (c i₀ j * wick c ((s.erase i₀).erase j) -
              c' i₀ j * wick c' ((s.erase i₀).erase j))
          ≤ ∑ _j ∈ s.erase i₀, 2 * K * K₁ * η := Finset.sum_le_sum fun j hj => by
            have hjs := Finset.mem_of_mem_erase hj
            have hsplit : c i₀ j * wick c ((s.erase i₀).erase j) -
                c' i₀ j * wick c' ((s.erase i₀).erase j) =
                (c i₀ j - c' i₀ j) * wick c ((s.erase i₀).erase j) +
                  c' i₀ j * (wick c ((s.erase i₀).erase j) - wick c' ((s.erase i₀).erase j)) := by
              ring
            rw [hsplit]
            calc _ ≤ pairNorm A ((c i₀ j - c' i₀ j) * wick c ((s.erase i₀).erase j)) +
                  pairNorm A (c' i₀ j *
                    (wick c ((s.erase i₀).erase j) - wick c' ((s.erase i₀).erase j))) :=
                  pairNorm_add_le hA _ _
              _ ≤ η * K₁ + K * (K₁ * η) := add_le_add
                  ((pairNorm_mul_le hA _ _).trans (mul_le_mul (hcc _ hi₀ j hjs) (hrec j).1
                    (pairNorm_nonneg hA _) hη))
                  ((pairNorm_mul_le hA _ _).trans (mul_le_mul (hc' _ hi₀ j hjs) (hrec j).2
                    (pairNorm_nonneg hA _) (by linarith)))
              _ ≤ _ := by nlinarith [mul_nonneg hη (by linarith : (0 : ℝ) ≤ K₁)]
        _ = (s.erase i₀).card * (2 * K * K₁ * η) := by simp
        _ ≤ (n + 1) * (2 * K * K₁ * η) :=
            mul_le_mul_of_nonneg_right hcount (mul_nonneg (by nlinarith) hη)
        _ = _ := by ring

/-! ### 2. Connected parts -/

section Ursell

variable {τ R : Type} [DecidableEq τ] [CommRing R]

/-- Connected part of the moment functions `N` and `D`: `N S = ∑_{T ⊆ S} ursell T * D (S \ T)`. -/
noncomputable def ursell (N D : Finset τ → R) (S : Finset τ) : R :=
  N S - ∑ T ∈ S.ssubsets.attach, ursell N D T.1 * D (S \ T.1)
termination_by S.card
decreasing_by exact Finset.card_lt_card (Finset.mem_ssubsets.mp T.2)

lemma ursell_eq (N D : Finset τ → R) (S : Finset τ) :
    ursell N D S = N S - ∑ T ∈ S.ssubsets, ursell N D T * D (S \ T) := by
  rw [ursell]
  congr 1
  exact Finset.sum_attach S.ssubsets fun T => ursell N D T * D (S \ T)

/-- The defining identity. -/
lemma sum_ursell (N D : Finset τ → R) (hD : D ∅ = 1) (S : Finset τ) :
    ∑ T ∈ S.powerset, ursell N D T * D (S \ T) = N S := by
  have h : S.powerset = insert S S.ssubsets := by
    ext T
    simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_ssubsets]
    exact ⟨fun h => h.eq_or_ssubset, fun h => h.elim (fun h => h ▸ subset_rfl) fun h => h.subset⟩
  rw [h, Finset.sum_insert (fun h => (Finset.mem_ssubsets.mp h).ne rfl), sdiff_self,
    Finset.bot_eq_empty, hD, mul_one, ursell_eq N D S]
  ring

/-- The connected part depends only on the moments of the subsets. -/
lemma ursell_congr {N N' D D' : Finset τ → R} {S : Finset τ} (hN : ∀ T ⊆ S, N T = N' T)
    (hD : ∀ T ⊆ S, D T = D' T) : ursell N D S = ursell N' D' S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rw [ursell_eq, ursell_eq, hN S subset_rfl]
    congr 1
    refine Finset.sum_congr rfl fun T hT => ?_
    have hT' := Finset.mem_ssubsets.mp hT
    rw [ih T hT' (fun U hU => hN U (hU.trans hT'.subset)) fun U hU => hD U (hU.trans hT'.subset),
      hD _ Finset.sdiff_subset]

lemma map_ursell {R' : Type} [CommRing R'] (φ : R →+* R') (N D : Finset τ → R) (S : Finset τ) :
    φ (ursell N D S) = ursell (fun T => φ (N T)) (fun T => φ (D T)) S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rw [ursell_eq, ursell_eq, map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [map_mul, ih T (Finset.mem_ssubsets.mp hT)]

/-- The connected part vanishes if a nonempty group of factors is decoupled from the anchored factor
and from the other factors. -/
theorem ursell_eq_zero_of_split {N D : Finset τ → R} (hD0 : D ∅ = 1) (B : Finset τ) {S : Finset τ}
    (hN : ∀ T ⊆ S, N T = N (T \ B) * D (T ∩ B)) (hD : ∀ T ⊆ S, D T = D (T \ B) * D (T ∩ B))
    (hS : (S ∩ B).Nonempty) : ursell N D S = 0 := by
  induction S using Finset.strongInduction with
  | H S ih =>
    have hSB : S \ B ⊂ S := by
      obtain ⟨x, hx⟩ := hS
      rw [Finset.mem_inter] at hx
      exact Finset.ssubset_iff_of_subset Finset.sdiff_subset |>.mpr
        ⟨x, hx.1, fun h => (Finset.mem_sdiff.mp h).2 hx.2⟩
    have hsub : (S \ B).powerset ⊆ S.ssubsets := fun T hT =>
      Finset.mem_ssubsets.mpr ((Finset.mem_powerset.mp hT).trans_ssubset hSB)
    have hrest : ∀ T ∈ S.ssubsets, T ∉ (S \ B).powerset → ursell N D T * D (S \ T) = 0 := by
      intro T hT hT'
      have hTS := Finset.mem_ssubsets.mp hT
      have hne : (T ∩ B).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        refine hT' (Finset.mem_powerset.mpr fun x hx => Finset.mem_sdiff.mpr ⟨hTS.subset hx, fun hB => ?_⟩)
        have : x ∈ T ∩ B := Finset.mem_inter.mpr ⟨hx, hB⟩
        rw [hempty] at this
        exact absurd this (Finset.notMem_empty x)
      rw [ih T hTS (fun U hU => hN U (hU.trans hTS.subset)) (fun U hU => hD U (hU.trans hTS.subset))
        hne, zero_mul]
    rw [ursell_eq, ← Finset.sum_subset hsub hrest]
    have hterm : ∀ T ∈ (S \ B).powerset, ursell N D T * D (S \ T) =
        (ursell N D T * D ((S \ B) \ T)) * D (S ∩ B) := by
      intro T hT
      have hTB := Finset.mem_powerset.mp hT
      have h1 : (S \ T) \ B = (S \ B) \ T := by
        ext x; simp only [Finset.mem_sdiff]; tauto
      have h2 : (S \ T) ∩ B = S ∩ B := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hx =>
          (Finset.mem_sdiff.mp (hTB hx)).2 h.2⟩, h.2⟩⟩
      rw [hD (S \ T) Finset.sdiff_subset, h1, h2]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_ursell N D hD0, ← hN S subset_rfl, sub_self]

end Ursell

/-- Size and Lipschitz bound of the connected part. -/
theorem ursell_bounds {τ : Type} [DecidableEq τ] (n : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    ∃ K' : ℝ, 1 ≤ K' ∧ ∀ {A η : ℝ}, 0 ≤ A → 0 ≤ η → ∀ (N N' D D' : Finset τ → RPair) (S : Finset τ),
      S.card ≤ n → (∀ T ⊆ S, pairNorm A (N T) ≤ K) → (∀ T ⊆ S, pairNorm A (D T) ≤ K) →
      (∀ T ⊆ S, pairNorm A (D' T) ≤ K) → (∀ T ⊆ S, pairNorm A (N T - N' T) ≤ K * η) →
      (∀ T ⊆ S, pairNorm A (D T - D' T) ≤ K * η) →
      pairNorm A (ursell N D S) ≤ K' ∧ pairNorm A (ursell N D S - ursell N' D' S) ≤ K' * η := by
  induction n with
  | zero =>
    refine ⟨K, hK, fun hA _ N N' D D' S hS hN _ _ hNN _ => ?_⟩
    have hS' := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    subst hS'
    have he : (∅ : Finset τ).ssubsets = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      exact fun T hT => Finset.not_ssubset_empty T (Finset.mem_ssubsets.mp hT)
    rw [ursell_eq, ursell_eq]
    simp only [he, Finset.sum_empty, sub_zero]
    exact ⟨hN ∅ subset_rfl, hNN ∅ subset_rfl⟩
  | succ n ih =>
    obtain ⟨K₁, hK₁, h1⟩ := ih
    have hKK : 1 ≤ K * K₁ := one_le_mul_of_one_le_of_one_le hK hK₁
    have h2n : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
    refine ⟨K + 2 ^ (n + 1) * (2 * K * K₁), by nlinarith [mul_le_mul h2n hKK zero_le_one (by positivity)],
      fun {A η} hA hη N N' D D' S hS hN hD hD' hNN hDD => ?_⟩
    have hcount : (S.ssubsets.card : ℝ) ≤ 2 ^ (n + 1) := by
      have h2 : S.ssubsets.card ≤ S.powerset.card := Finset.card_le_card fun T hT =>
        Finset.mem_powerset.mpr (Finset.mem_ssubsets.mp hT).subset
      rw [Finset.card_powerset] at h2
      exact_mod_cast h2.trans (Nat.pow_le_pow_right (by norm_num) hS)
    have hrec : ∀ T ∈ S.ssubsets, pairNorm A (ursell N D T) ≤ K₁ ∧
        pairNorm A (ursell N D T - ursell N' D' T) ≤ K₁ * η := fun T hT => by
      have hT' := Finset.mem_ssubsets.mp hT
      have hcard : T.card ≤ n := by have := Finset.card_lt_card hT'; omega
      exact h1 hA hη N N' D D' T hcard (fun U hU => hN U (hU.trans hT'.subset))
        (fun U hU => hD U (hU.trans hT'.subset)) (fun U hU => hD' U (hU.trans hT'.subset))
        (fun U hU => hNN U (hU.trans hT'.subset)) fun U hU => hDD U (hU.trans hT'.subset)
    have hKK0 : 0 ≤ 2 * K * K₁ := by nlinarith
    rw [ursell_eq N D S, ursell_eq N' D' S]
    constructor
    · rw [sub_eq_add_neg]
      refine (pairNorm_add_le hA _ _).trans (add_le_add (hN S subset_rfl) ?_)
      rw [pairNorm_neg]
      refine (pairNorm_sum_le hA _ _).trans ?_
      calc ∑ T ∈ S.ssubsets, pairNorm A (ursell N D T * D (S \ T))
          ≤ ∑ _T ∈ S.ssubsets, 2 * K * K₁ := Finset.sum_le_sum fun T hT => by
            calc _ ≤ pairNorm A (ursell N D T) * pairNorm A (D (S \ T)) := pairNorm_mul_le hA _ _
              _ ≤ K₁ * K := mul_le_mul (hrec T hT).1 (hD _ Finset.sdiff_subset)
                  (pairNorm_nonneg hA _) (by linarith)
              _ ≤ _ := by nlinarith
        _ = S.ssubsets.card * (2 * K * K₁) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hcount hKK0
    · have hsplit : N S - ∑ T ∈ S.ssubsets, ursell N D T * D (S \ T) -
          (N' S - ∑ T ∈ S.ssubsets, ursell N' D' T * D' (S \ T)) =
          (N S - N' S) + -(∑ T ∈ S.ssubsets, ((ursell N D T - ursell N' D' T) * D' (S \ T) +
            ursell N D T * (D (S \ T) - D' (S \ T)))) := by
        rw [show (∑ T ∈ S.ssubsets, ((ursell N D T - ursell N' D' T) * D' (S \ T) +
            ursell N D T * (D (S \ T) - D' (S \ T)))) =
            ∑ T ∈ S.ssubsets, (ursell N D T * D (S \ T) - ursell N' D' T * D' (S \ T)) from
          Finset.sum_congr rfl fun T _ => by ring, Finset.sum_sub_distrib]
        ring
      rw [hsplit]
      refine (pairNorm_add_le hA _ _).trans ?_
      rw [pairNorm_neg, add_mul]
      refine add_le_add (hNN S subset_rfl) ((pairNorm_sum_le hA _ _).trans ?_)
      calc _ ≤ ∑ _T ∈ S.ssubsets, 2 * K * K₁ * η := Finset.sum_le_sum fun T hT => by
            calc _ ≤ pairNorm A ((ursell N D T - ursell N' D' T) * D' (S \ T)) +
                  pairNorm A (ursell N D T * (D (S \ T) - D' (S \ T))) := pairNorm_add_le hA _ _
              _ ≤ (K₁ * η) * K + K₁ * (K * η) := add_le_add
                  ((pairNorm_mul_le hA _ _).trans (mul_le_mul (hrec T hT).2 (hD' _ Finset.sdiff_subset)
                    (pairNorm_nonneg hA _) (mul_nonneg (by linarith) hη)))
                  ((pairNorm_mul_le hA _ _).trans (mul_le_mul (hrec T hT).1 (hDD _ Finset.sdiff_subset)
                    (pairNorm_nonneg hA _) (by linarith)))
              _ = _ := by ring
        _ = S.ssubsets.card * (2 * K * K₁ * η) := by simp
        _ ≤ 2 ^ (n + 1) * (2 * K * K₁ * η) :=
            mul_le_mul_of_nonneg_right hcount (mul_nonneg hKK0 hη)
        _ = _ := by ring

/-- The connected part is linear and continuous in each factor: if the factor `t` is a convergent sum, so
is the connected part. -/
theorem hasSum_ursell {τ κ : Type} [DecidableEq τ] {N D : Finset τ → ℝ} {N' D' : κ → Finset τ → ℝ}
    {a : κ → ℝ} {t : τ} (hN : ∀ S, t ∈ S → HasSum (fun i => a i * N' i S) (N S))
    (hD : ∀ S, t ∈ S → HasSum (fun i => a i * D' i S) (D S))
    (hN0 : ∀ S, t ∉ S → ∀ i, N' i S = N S) (hD0 : ∀ S, t ∉ S → ∀ i, D' i S = D S) (S : Finset τ)
    (ht : t ∈ S) : HasSum (fun i => a i * ursell (N' i) (D' i) S) (ursell N D S) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    simp_rw [ursell_eq _ _ S, mul_sub, Finset.mul_sum]
    refine (hN S ht).sub (hasSum_sum fun T hT => ?_)
    have hT' := Finset.mem_ssubsets.mp hT
    by_cases htT : t ∈ T
    · have h1 := (ih T hT' htT).mul_right (D (S \ T))
      refine h1.congr_fun fun i => ?_
      rw [hD0 (S \ T) (fun h => (Finset.mem_sdiff.mp h).2 htT) i, mul_assoc]
    · have h1 := (hD (S \ T) (Finset.mem_sdiff.mpr ⟨ht, htT⟩)).mul_left (ursell N D T)
      refine h1.congr_fun fun i => ?_
      rw [ursell_congr (N := N' i) (D := D' i) (N' := N) (D' := D)
        (fun U hU => hN0 U (fun h => htT (hU h)) i) fun U hU => hD0 U (fun h => htT (hU h)) i]
      ring

/-- The connected part is linear and continuous in the anchored factor. -/
theorem hasSum_ursell_anchor {τ κ : Type} [DecidableEq τ] {N D : Finset τ → ℝ}
    {N' : κ → Finset τ → ℝ} {a : κ → ℝ} (hN : ∀ S, HasSum (fun i => a i * N' i S) (N S))
    (S : Finset τ) : HasSum (fun i => a i * ursell (N' i) D S) (ursell N D S) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    simp_rw [ursell_eq _ _ S, mul_sub, Finset.mul_sum]
    refine (hN S).sub (hasSum_sum fun T hT => ?_)
    refine ((ih T (Finset.mem_ssubsets.mp hT)).mul_right (D (S \ T))).congr_fun fun i => ?_
    rw [mul_assoc]

end PCMMassGap
