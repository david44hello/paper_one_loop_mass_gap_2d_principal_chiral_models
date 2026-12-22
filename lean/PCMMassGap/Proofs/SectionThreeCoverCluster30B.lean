-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.PolymerGasDefs
public import PCMMassGap.Proofs.SectionThreeCoverJoinAct30B
import Mathlib

/-!
# Section 3, the cover: connected sums with loads

The logarithm of a gas of polymers `(X, s)` with a support and a load is a sum over tuples of polymers with
the connected-graph coefficient. `clusG` collects the tuples with a given union of supports `Y` and a given
sum of loads `s`. Every load is at least one, so this is a finite sum.

* `clus_hit_fintype`: the norm of the connected sums, from `KoteckyPreissFacts`.
* `gasZ_eq_exp`: the gas is the exponential of the sum of all connected sums.
* `clusG_image`: transport under injective maps of sites.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Topology
open Classical Filter

/-! ### 1. The connected-graph coefficient -/

/-- The connected-graph coefficient of a relation on `Fin n`: the sum of `(-1)^|E|` over the connected
spanning sets `E` of edges of the relation. -/
noncomputable def ursOf {n : ℕ} (r : Fin n → Fin n → Prop) : ℝ :=
  ∑ E ∈ ((Finset.univ ×ˢ Finset.univ).filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ r e.1 e.2)).powerset.filter
    (fun E : Finset (Fin n × Fin n) =>
      ∀ u v : Fin n, Relation.ReflTransGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) u v), (-1 : ℝ) ^ E.card

lemma ursellCoeff_eq {Pol : Type} [Fintype Pol] [DecidableEq Pol] (G : FinitePolymerGas Pol) {n : ℕ}
    (γ : Fin n → Pol) : ursellCoeff G γ = ursOf fun i j => G.incomp (γ i) (γ j) := by
  unfold ursellCoeff ursOf
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext E; simp only [Finset.mem_filter, Finset.mem_powerset]

/-- If the coefficient is not zero, the relation connects all indices. -/
lemma connected_of_ursOf_ne_zero {n : ℕ} {r : Fin n → Fin n → Prop} (h : ursOf r ≠ 0) (u v : Fin n) :
    Relation.ReflTransGen (fun a b => r a b ∨ r b a) u v := by
  obtain ⟨E, hE, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hE
  have h1 := Finset.mem_powerset.mp h1
  refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ (h2 u v)
  rcases hab with hab | hab
  · exact Or.inl (Finset.mem_filter.mp (h1 hab)).2.2
  · exact Or.inr (Finset.mem_filter.mp (h1 hab)).2.2

lemma ursOf_one (r : Fin 1 → Fin 1 → Prop) : ursOf r = 1 := by
  unfold ursOf
  have h1 : (Finset.univ ×ˢ Finset.univ).filter (fun e : Fin 1 × Fin 1 => e.1 < e.2 ∧ r e.1 e.2) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun e _ h => by
      have h2 := h.1; rw [Subsingleton.elim e.1 e.2] at h2; exact lt_irrefl _ h2
  rw [h1, Finset.powerset_empty, Finset.filter_singleton, ite_eq_left]
  · simp
  · intro u v; rw [Subsingleton.elim u v]

/-! ### 2. Connected sums -/

section Defs

variable {Site : Type*} [DecidableEq Site]

/-- Two polymers of a tuple meet. -/
def meetRel {n : ℕ} (γ : Fin n → Finset Site) (i j : Fin n) : Prop := ¬Disjoint (γ i) (γ j)

/-- Tuples of polymers with union `Y` and total load `s`. -/
noncomputable def clusIdx (Y : Finset Site) (s n : ℕ) : Finset (Fin n → Finset Site × ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Y.powerset ×ˢ Finset.range (s + 1)).filter fun γ =>
    (Finset.univ.biUnion fun i => (γ i).1) = Y ∧ ∑ i, (γ i).2 = s

/-- Connected sum with union `Y` and total load `s`, over tuples of at least `j` polymers. The factor `c`
is the coefficient of the tuple. -/
noncomputable def clusG (j : ℕ) (c : ∀ n : ℕ, (Fin n → Fin n → Prop) → ℝ) (k : Finset Site → ℕ → ℝ)
    (Y : Finset Site) (s : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc j s, ∑ γ ∈ clusIdx Y s n, c n (meetRel fun i => (γ i).1) * ∏ i, k (γ i).1 (γ i).2

/-- Coefficients of the logarithm. -/
noncomputable def logCoef (n : ℕ) (r : Fin n → Fin n → Prop) : ℝ := ((n.factorial : ℝ))⁻¹ * ursOf r

/-- Absolute values of the coefficients of the logarithm. -/
noncomputable def absCoef (n : ℕ) (r : Fin n → Fin n → Prop) : ℝ := |logCoef n r|

lemma absCoef_nonneg (n : ℕ) (r : Fin n → Fin n → Prop) : 0 ≤ absCoef n r := abs_nonneg _

lemma mem_clusIdx {Y : Finset Site} {s n : ℕ} {γ : Fin n → Finset Site × ℕ} :
    γ ∈ clusIdx Y s n ↔ (Finset.univ.biUnion fun i => (γ i).1) = Y ∧ ∑ i, (γ i).2 = s := by
  unfold clusIdx
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_product.mpr
    ⟨Finset.mem_powerset.mpr ?_, Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)⟩, h⟩⟩
  · rw [← h.1]; exact Finset.subset_biUnion_of_mem (fun i => (γ i).1) (Finset.mem_univ i)
  · rw [← h.2]; exact Finset.single_le_sum (f := fun i => (γ i).2) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)

lemma clusIdx_sub {Y : Finset Site} {s n : ℕ} {γ : Fin n → Finset Site × ℕ} (h : γ ∈ clusIdx Y s n)
    (i : Fin n) : (γ i).1 ⊆ Y ∧ (γ i).2 ≤ s := by
  obtain ⟨h1, h2⟩ := mem_clusIdx.mp h
  exact ⟨by rw [← h1]; exact Finset.subset_biUnion_of_mem (fun i => (γ i).1) (Finset.mem_univ i),
    h2 ▸ Finset.single_le_sum (f := fun i => (γ i).2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)⟩

lemma clusG_congr {j : ℕ} {c : ∀ n : ℕ, (Fin n → Fin n → Prop) → ℝ} {k k' : Finset Site → ℕ → ℝ}
    {Y : Finset Site} {s : ℕ} (h : ∀ X ⊆ Y, ∀ s' ≤ s, k X s' = k' X s') :
    clusG j c k Y s = clusG j c k' Y s :=
  Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun γ hγ => by
    rw [Finset.prod_congr rfl fun i _ => h _ (clusIdx_sub hγ i).1 _ (clusIdx_sub hγ i).2]

/-- A nonzero connected sum contains a connected tuple of nonzero polymers. -/
lemma exists_tuple_of_clusG_ne_zero {j : ℕ} {c : ∀ n : ℕ, (Fin n → Fin n → Prop) → ℝ}
    {k : Finset Site → ℕ → ℝ} {Y : Finset Site} {s : ℕ} (h : clusG j c k Y s ≠ 0) :
    ∃ n, j ≤ n ∧ ∃ γ ∈ clusIdx Y s n, c n (meetRel fun i => (γ i).1) ≠ 0 ∧
      ∀ i, k (γ i).1 (γ i).2 ≠ 0 := by
  obtain ⟨n, hn, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨γ, hγ, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  exact ⟨n, (Finset.mem_Icc.mp hn).1, γ, hγ, left_ne_zero_of_mul h2,
    fun i => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h2) i (Finset.mem_univ i)⟩

lemma abs_clusG_le {j : ℕ} {k N : Finset Site → ℕ → ℝ} (h : ∀ X s, |k X s| ≤ N X s) (Y : Finset Site)
    (s : ℕ) : |clusG j logCoef k Y s| ≤ clusG j absCoef N Y s := by
  unfold clusG
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ _ => ?_))
  rw [abs_mul, Finset.abs_prod]
  exact mul_le_mul_of_nonneg_left (prod_le_prod_nonneg _ (fun _ _ => abs_nonneg _) fun i _ => h _ _)
    (abs_nonneg _)

lemma clusG_nonneg {j : ℕ} {N : Finset Site → ℕ → ℝ} (h : ∀ X s, 0 ≤ N X s) (Y : Finset Site) (s : ℕ) :
    0 ≤ clusG j absCoef N Y s :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (absCoef_nonneg _ _) (Finset.prod_nonneg fun _ _ => h _ _)

/-- Splitting off the tuples with one polymer. -/
lemma clusG_one_eq (k : Finset Site → ℕ → ℝ) (hk : ∀ X, k X 0 = 0) (Y : Finset Site) (s : ℕ) :
    clusG 1 logCoef k Y s = k Y s + clusG 2 logCoef k Y s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [clusG, hk]
  unfold clusG
  rw [← Finset.sum_erase_add _ _ (Finset.mem_Icc.mpr ⟨le_rfl, hs⟩ : 1 ∈ Finset.Icc 1 s), add_comm]
  congr 1
  · have h1 : clusIdx Y s 1 = {fun _ => (Y, s)} := by
      ext γ
      rw [mem_clusIdx, Finset.mem_singleton]
      simp only [Finset.univ_unique, Finset.singleton_biUnion]
      constructor
      · rintro ⟨h1, h2⟩; funext i; rw [Subsingleton.elim i 0]; exact Prod.ext h1 h2
      · rintro rfl; exact ⟨rfl, rfl⟩
    rw [h1, Finset.sum_singleton]
    simp [logCoef, ursOf_one]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n; simp only [Finset.mem_erase, Finset.mem_Icc]; omega

end Defs

/-- **Transport.** Connected sums are transported by maps that are injective on the support. -/
theorem clusG_image {Site Site' : Type*} [DecidableEq Site] [DecidableEq Site'] {φ : Site → Site'}
    {Y : Finset Site} {s : ℕ} (hφ : Set.InjOn φ ↑Y) (j : ℕ) (c : ∀ n : ℕ, (Fin n → Fin n → Prop) → ℝ)
    {k : Finset Site → ℕ → ℝ} {k' : Finset Site' → ℕ → ℝ}
    (hk : ∀ X ⊆ Y, ∀ s' ≤ s, k' (X.image φ) s' = k X s') :
    clusG j c k' (Y.image φ) s = clusG j c k Y s := by
  unfold clusG
  refine Finset.sum_congr rfl fun n _ => ?_
  symm
  refine Finset.sum_bij (fun γ _ i => ((γ i).1.image φ, (γ i).2)) ?_ ?_ ?_ ?_
  · intro γ hγ
    obtain ⟨h1, h2⟩ := mem_clusIdx.mp hγ
    refine mem_clusIdx.mpr ⟨?_, h2⟩
    rw [← h1, Finset.biUnion_image]
  · intro γ hγ γ' hγ' h
    funext i
    have h1 := congrFun h i
    rw [Prod.mk.injEq] at h1
    exact Prod.ext (image_inj_of_subset hφ (clusIdx_sub hγ i).1 (clusIdx_sub hγ' i).1 h1.1) h1.2
  · intro γ' hγ'
    have h1 : ∀ i, ∃ X ⊆ Y, X.image φ = (γ' i).1 := fun i => by
      obtain ⟨X, hX, hX'⟩ := Finset.subset_image_iff.mp (clusIdx_sub hγ' i).1
      exact ⟨X, by exact_mod_cast hX, hX'⟩
    choose X hX hX' using h1
    refine ⟨fun i => (X i, (γ' i).2), mem_clusIdx.mpr ⟨?_, (mem_clusIdx.mp hγ').2⟩, ?_⟩
    · refine image_inj_of_subset hφ (Finset.biUnion_subset.mpr fun i _ => hX i) subset_rfl ?_
      rw [Finset.biUnion_image, ← (mem_clusIdx.mp hγ').1]
      exact Finset.biUnion_congr rfl fun i _ => hX' i
    · funext i; exact Prod.ext (hX' i) rfl
  · intro γ hγ
    have h1 : (meetRel fun i => (γ i).1) = meetRel fun i => (γ i).1.image φ := by
      funext i i'
      exact propext (not_congr (disjoint_image_of_injOn hφ (clusIdx_sub hγ i).1
        (clusIdx_sub hγ i').1).symm)
    rw [h1]
    congr 1
    exact Finset.prod_congr rfl fun i _ => (hk _ (clusIdx_sub hγ i).1 _ (clusIdx_sub hγ i).2).symm

/-! ### 3. The cluster expansion on a finite set of sites -/

section KP

variable {Site : Type} [DecidableEq Site] [Fintype Site]

omit [Fintype Site] in
lemma sum_biUnion_le {ι : Type*} [DecidableEq ι] (Y : Finset Site) (t : Site → Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) : ∑ i ∈ Y.biUnion t, f i ≤ ∑ x ∈ Y, ∑ i ∈ t x, f i := by
  induction Y using Finset.induction_on with
  | empty => simp
  | insert x Y hx ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hx]
    have h1 := Finset.sum_union_inter (s₁ := t x) (s₂ := Y.biUnion t) (f := f)
    have h2 : 0 ≤ ∑ i ∈ t x ∩ Y.biUnion t, f i := Finset.sum_nonneg fun i _ => hf i
    linarith

/-- The gas of nonempty sets with disjoint supports. -/
noncomputable def gasZ (v : Finset Site → ℝ) : ℝ :=
  ∑ Γ ∈ (Finset.univ : Finset (Finset (Finset Site))).filter (fun Γ : Finset (Finset Site) =>
    (∀ X ∈ Γ, X.Nonempty) ∧ (↑Γ : Set (Finset Site)).PairwiseDisjoint id), ∏ X ∈ Γ, v X

/-- The gas of all sets with one extra polymer `none` of weight zero, which is incompatible with the sets that
meet `U`. -/
noncomputable def rootGas (v : Finset Site → ℝ) (U : Finset Site) :
    FinitePolymerGas (Option (Finset Site)) where
  incomp := fun a b => a = b ∨ match a, b with
    | none, none => True
    | none, some X => ¬Disjoint U X
    | some X, none => ¬Disjoint U X
    | some X, some Y => ¬Disjoint X Y
  incomp_dec := fun _ _ => Classical.propDecidable _
  incomp_refl := fun _ => Or.inl rfl
  incomp_symm := fun a b h => by
    rcases h with h | h
    · exact Or.inl h.symm
    · right
      cases a <;> cases b
      · trivial
      · exact h
      · exact h
      · exact fun hd => h hd.symm
  w := fun a => match a with
    | none => 0
    | some X => v X

lemma rootGas_criterion {v : Finset Site → ℝ} (hv : v ∅ = 0) {K ν : ℝ} (hK : 0 < K) (hKν : K * ν ≤ 1)
    (hhit : ∀ x : Site, ∑ X ∈ (Finset.univ : Finset (Finset Site)).filter (fun X => x ∈ X),
      |v X| * Real.exp ((X.card : ℝ) / K) ≤ ν) (U : Finset Site) (a : Option (Finset Site)) :
    ∑ b ∈ (Finset.univ : Finset (Option (Finset Site))).filter (fun b => (rootGas v U).incomp a b),
      |(rootGas v U).w b| * Real.exp ((match b with
        | none => (U.card : ℝ) * ν
        | some X => (X.card : ℝ) / K) + 0) ≤ match a with
        | none => (U.card : ℝ) * ν
        | some X => (X.card : ℝ) / K := by
  -- the sum over the sets that meet a given set
  have hmeet : ∀ Y : Finset Site, ∑ X ∈ (Finset.univ : Finset (Finset Site)).filter
      (fun X => ¬Disjoint Y X), |v X| * Real.exp ((X.card : ℝ) / K) ≤ (Y.card : ℝ) * ν := by
    intro Y
    have h1 : (Finset.univ : Finset (Finset Site)).filter (fun X => ¬Disjoint Y X) ⊆
        Y.biUnion fun x => (Finset.univ : Finset (Finset Site)).filter fun X => x ∈ X := by
      intro X hX
      obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hX).2
      exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg h1 fun X _ _ => by positivity).trans ?_
    refine (sum_biUnion_le _ _ _ fun X => by positivity).trans ?_
    refine (Finset.sum_le_sum fun x _ => hhit x).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  have hsome : ∀ (p : Option (Finset Site) → Prop) (Y : Finset Site),
      (∀ X, p (some X) → v X ≠ 0 → ¬Disjoint Y X) →
      ∑ b ∈ (Finset.univ : Finset (Option (Finset Site))).filter p,
        |(rootGas v U).w b| * Real.exp ((match b with
          | none => (U.card : ℝ) * ν
          | some X => (X.card : ℝ) / K) + 0) ≤ (Y.card : ℝ) * ν := by
    intro p Y hp
    rw [Finset.sum_filter, Fintype.sum_option]
    have h0 : (if p none then |(rootGas v U).w none| * Real.exp ((U.card : ℝ) * ν + 0) else 0) = 0 := by
      have : (rootGas v U).w none = 0 := rfl
      rw [this]; simp
    refine le_trans (le_of_eq (by rw [h0, zero_add])) ((Finset.sum_le_sum fun X _ => ?_).trans
      ((Finset.sum_filter _ _).symm.le.trans (hmeet Y)))
    have h1 : (rootGas v U).w (some X) = v X := rfl
    rw [h1]
    by_cases hX : p (some X)
    · rw [ite_eq_left hX]
      by_cases hv0 : v X = 0
      · rw [hv0]; simp
      · rw [ite_eq_left (hp X hX hv0), add_zero]
    · rw [ite_eq_right hX]; split_ifs <;> positivity
  cases a with
  | none =>
    refine hsome _ U fun X h _ => ?_
    rcases h with h | h
    · exact absurd h (by simp)
    · exact h
  | some Y =>
    refine (hsome _ Y fun X h hX => ?_).trans ?_
    · rcases h with h | h
      · have h1 : Y = X := Option.some.inj h
        subst h1
        intro hd
        rw [Finset.disjoint_self_iff_empty] at hd
        rw [hd] at hX; exact hX hv
      · exact h
    · change (Y.card : ℝ) * ν ≤ (Y.card : ℝ) / K
      rw [le_div_iff₀ hK]
      have h1 : (Y.card : ℝ) * ν * K = (Y.card : ℝ) * (K * ν) := by ring
      rw [h1]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) hKν

/-- Sums over tuples of polymers of the gas with a root are sums over tuples of sets. -/
lemma sum_tuples_rootGas {v : Finset Site → ℝ} (hv : v ∅ = 0) (U : Finset Site) {n : ℕ}
    (F : ℝ → ℝ) (hF : F 0 = 0) (p : (Fin n → Option (Finset Site)) → Prop) [DecidablePred p] :
    ∑ γ : Fin n → (Finset.univ : Finset (Option (Finset Site))),
      (if p (fun i => (γ i).1) then F (ursellCoeff (rootGas v U) (fun i => (γ i).1) *
        ∏ i, (rootGas v U).w (γ i).1) else 0) =
      ∑ X : Fin n → Finset Site, if p (fun i => some (X i)) then F (ursOf (meetRel X) * ∏ i, v (X i))
        else 0 := by
  symm
  refine Fintype.sum_of_injective (fun X i => ⟨some (X i), Finset.mem_univ _⟩) ?_ _ _ ?_ ?_
  · intro X X' h
    funext i
    exact Option.some.inj (congrArg Subtype.val (congrFun h i))
  · intro γ hγ
    have h1 : ∃ i, (γ i).1 = none := by
      by_contra h
      push Not at h
      refine hγ ⟨fun i => (γ i).1.get (Option.ne_none_iff_isSome.mp (h i)), ?_⟩
      funext i; exact Subtype.ext (Option.some_get _)
    obtain ⟨i, hi⟩ := h1
    have h2 : ∏ i, (rootGas v U).w (γ i).1 = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; rfl)
    rw [h2, mul_zero, hF, ite_self]
  · intro X
    dsimp only
    have h1 : ∏ i, (rootGas v U).w (some (X i)) = ∏ i, v (X i) := rfl
    rw [h1]
    by_cases h0 : ∏ i, v (X i) = 0
    · rw [h0, mul_zero, mul_zero]
    · have h2 : ursellCoeff (rootGas v U) (fun i => some (X i)) = ursOf (meetRel X) := by
        rw [ursellCoeff_eq]
        congr 1
        funext i j
        refine propext ⟨fun h => ?_, fun h => Or.inr h⟩
        rcases h with h | h
        · have h3 : X i = X j := Option.some.inj h
          intro hd
          rw [h3, Finset.disjoint_self_iff_empty] at hd
          exact Finset.prod_ne_zero_iff.mp h0 j (Finset.mem_univ j) (by rw [hd]; exact hv)
        · exact h
      rw [h2]

lemma polymerZ_rootGas {v : Finset Site → ℝ} (hv : v ∅ = 0) (U : Finset Site) :
    polymerZ (rootGas v U) Finset.univ = gasZ v := by
  unfold polymerZ gasZ
  symm
  refine Finset.sum_bij_ne_zero (fun Γ _ _ => Γ.image some) ?_ ?_ ?_ ?_
  · intro Γ hΓ _
    obtain ⟨-, -, h2⟩ := Finset.mem_filter.mp hΓ
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    intro a ha b hb hab h
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hb
    rcases h with h | h
    · exact hab h
    · exact h (h2 (Finset.mem_coe.mpr hX) (Finset.mem_coe.mpr hY) fun hXY => hab (by rw [hXY]))
  · intro Γ _ _ Γ' _ _ h
    exact Finset.image_injective (Option.some_injective _) h
  · intro S hS h0
    obtain ⟨-, h1⟩ := Finset.mem_filter.mp hS
    have hw := Finset.prod_ne_zero_iff.mp h0
    have hnone : none ∉ S := fun h => hw none h rfl
    let Γ : Finset (Finset Site) := Finset.univ.filter fun X => some X ∈ S
    have himg : Γ.image some = S := by
      ext a
      constructor
      · intro ha
        obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp ha
        exact (Finset.mem_filter.mp hX).2
      · intro ha
        cases a with
        | none => exact absurd ha hnone
        | some X => exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
    have hprod : ∏ X ∈ Γ, v X = ∏ a ∈ S, (rootGas v U).w a := by
      rw [← himg, Finset.prod_image fun X _ Y _ h => Option.some.inj h]
      rfl
    refine ⟨Γ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun X hX => ?_, fun X hX Y hY hXY => ?_⟩,
      by rw [hprod]; exact h0, himg⟩
    · by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      subst h
      exact hw _ (Finset.mem_filter.mp hX).2 hv
    · by_contra h
      exact h1 _ (Finset.mem_filter.mp (Finset.mem_coe.mp hX)).2 _
        (Finset.mem_filter.mp (Finset.mem_coe.mp hY)).2 (fun h2 => hXY (Option.some.inj h2)) (Or.inr h)
  · intro Γ _ _
    rw [Finset.prod_image fun X _ Y _ h => Option.some.inj h]
    rfl

/-- The cluster expansion for sets with disjoint supports: the gas is positive, its logarithm is the connected
series, and the connected tuples that meet `U` have total absolute weight at most `|U| ν`. -/
theorem gasZ_log (G_kp : KoteckyPreissFacts) {v : Finset Site → ℝ} (hv : v ∅ = 0) {K ν : ℝ}
    (hK : 0 < K) (hν : 0 ≤ ν) (hKν : K * ν ≤ 1)
    (hhit : ∀ x : Site, ∑ X ∈ (Finset.univ : Finset (Finset Site)).filter (fun X => x ∈ X),
      |v X| * Real.exp ((X.card : ℝ) / K) ≤ ν) (U : Finset Site) :
    0 < gasZ v ∧
    HasSum (fun n : ℕ => if n = 0 then 0 else ∑ X : Fin n → Finset Site,
      logCoef n (meetRel X) * ∏ i, v (X i)) (Real.log (gasZ v)) ∧
    ∀ M : ℕ, ∑ n ∈ Finset.Icc 1 M, ∑ X : Fin n → Finset Site,
      (if ∃ i, ¬Disjoint U (X i) then absCoef n (meetRel X) * |∏ i, v (X i)| else 0) ≤ U.card * ν := by
  let a : Option (Finset Site) → ℝ := fun b => match b with
    | none => (U.card : ℝ) * ν
    | some X => (X.card : ℝ) / K
  have ha : ∀ b, 0 ≤ a b := fun b => by
    cases b with
    | none => exact mul_nonneg (Nat.cast_nonneg _) hν
    | some X => exact div_nonneg (Nat.cast_nonneg _) hK.le
  obtain ⟨h1, -, h3, h4⟩ := G_kp.kotecky_preiss_finite_empty_bg (rootGas v U) Finset.univ a (fun _ => 0)
    (fun b _ => ha b) (fun _ _ => le_rfl) (fun b _ => by
      have h := rootGas_criterion hv hK hKν hhit U b
      refine le_trans (le_of_eq ?_) h
      exact Finset.sum_congr (by ext; simp) fun _ _ => rfl)
  have hZ : polymerZ (rootGas v U) Finset.univ = gasZ v := polymerZ_rootGas hv U
  refine ⟨?_, ?_, fun M => ?_⟩
  · have h5 := h1 1 ⟨zero_le_one, le_rfl⟩
    have h6 : polymerZ (scaledPolymerGas (rootGas v U) 1) Finset.univ =
        polymerZ (rootGas v U) Finset.univ := by
      unfold polymerZ
      refine Finset.sum_congr ?_ fun S _ => ?_
      · ext S; simp only [Finset.mem_filter, Finset.mem_powerset]; exact Iff.rfl
      · exact Finset.prod_congr rfl fun b _ => one_mul _
    rwa [h6, hZ] at h5
  · rw [hZ] at h3
    convert h3 using 1
    funext n
    by_cases hn : n = 0
    · rw [ite_eq_left hn, ite_eq_left hn]
    · rw [ite_eq_right hn, ite_eq_right hn]
      have h5 := sum_tuples_rootGas hv U (n := n) id rfl fun _ => True
      simp only [ite_true, id] at h5
      rw [h5, Finset.mul_sum]
      exact Finset.sum_congr rfl fun X _ => by unfold logCoef; ring
  · obtain ⟨h5, h6⟩ := h4 none (Finset.mem_univ _) 0 le_rfl
    have h7 : a none * Real.exp (-0) = U.card * ν := by simp [a]
    rw [h7] at h6
    refine le_trans (le_trans (Finset.sum_le_sum fun n hn => ?_)
      (h5.sum_le_tsum (Finset.Icc 1 M) fun n _ => ?_)) h6
    · have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      rw [ite_eq_right hn0]
      have h8 := sum_tuples_rootGas hv U (n := n) (fun y => |y|) abs_zero
        fun γ => (∃ i, (rootGas v U).incomp none (γ i)) ∧ (0 : ℝ) ≤ ∑ _ : Fin n, (0 : ℝ)
      beta_reduce at h8
      refine le_of_eq ?_
      have h9 : ∀ X : Fin n → Finset Site, ((∃ i, (rootGas v U).incomp none (some (X i))) ∧
          (0 : ℝ) ≤ ∑ _ : Fin n, (0 : ℝ)) ↔ ∃ i, ¬Disjoint U (X i) := by
        intro X
        constructor
        · rintro ⟨⟨i, hi⟩, -⟩
          rcases hi with hi | hi
          · exact absurd hi (by simp)
          · exact ⟨i, hi⟩
        · rintro ⟨i, hi⟩
          exact ⟨⟨i, Or.inr hi⟩, by simp⟩
      simp only [h9] at h8
      refine Eq.trans ?_ (congrArg (fun y => ((n.factorial : ℝ))⁻¹ * y) h8.symm)
      beta_reduce
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun X _ => ?_
      split_ifs
      · unfold absCoef logCoef
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n.factorial : ℝ))⁻¹)]
        ring
      · rw [mul_zero]
    · split_ifs
      · exact le_rfl
      · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)

omit [DecidableEq Site] in
/-- A product of sums over loads, summed over tuples of supports, is a sum over tuples of polymers. -/
lemma sum_tuples_loads {n : ℕ} (S : ℕ) (F : (Fin n → Finset Site) → ℝ) (f : Finset Site → ℕ → ℝ) :
    ∑ γ ∈ Fintype.piFinset (fun _ : Fin n => (Finset.univ : Finset (Finset Site)) ×ˢ Finset.range S),
      F (fun i => (γ i).1) * ∏ i, f (γ i).1 (γ i).2 =
      ∑ X : Fin n → Finset Site, F X * ∏ i, ∑ s ∈ Finset.range S, f (X i) s := by
  simp only [Finset.prod_univ_sum, Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun γ _ => (fun i => (γ i).1, fun i => (γ i).2)) (fun p _ i => (p.1 i, p.2 i))
    ?_ ?_ ?_ ?_ ?_
  · intro γ hγ
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr fun i => ?_⟩
    exact (Finset.mem_product.mp (Fintype.mem_piFinset.mp hγ i)).2
  · intro p hp
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Fintype.mem_piFinset.mp (Finset.mem_product.mp hp).2 i⟩
  · intro γ _; rfl
  · intro p _; rfl
  · intro γ _; rfl

/-- Shape of the polymers in this section: nonempty, load at least one, at most `K` sites per unit of load. -/
def PolyOk (K : ℝ) (N : Finset Site → ℕ → ℝ) : Prop :=
  ∀ X s, N X s ≠ 0 → X.Nonempty ∧ 1 ≤ s ∧ (X.card : ℝ) ≤ K * s

/-- Hit norm of a function of supports and loads. -/
def PolyHit (A ν : ℝ) (N : Finset Site → ℕ → ℝ) : Prop :=
  ∀ (x : Site) (Λ : Finset (Finset Site × ℕ)),
    ∑ p ∈ Λ.filter (fun p => x ∈ p.1), Real.exp (A * p.2) * N p.1 p.2 ≤ ν

/-- The hypothesis of the cluster expansion for the sums over loads. -/
lemma hit_of_polyHit {N : Finset Site → ℕ → ℝ} {K B ν : ℝ} (hK : 0 < K) (hN : ∀ X s, 0 ≤ N X s)
    (hok : PolyOk K N) (hhit : PolyHit (B + 1) ν N) {v : Finset Site → ℝ} {S : ℕ}
    (hv : ∀ X, |v X| ≤ ∑ s ∈ Finset.range S, Real.exp (B * s) * N X s) (x : Site) :
    ∑ X ∈ (Finset.univ : Finset (Finset Site)).filter (fun X => x ∈ X),
      |v X| * Real.exp ((X.card : ℝ) / K) ≤ ν := by
  refine le_trans ?_ (hhit x (Finset.univ ×ˢ Finset.range S))
  have h1 : (((Finset.univ : Finset (Finset Site)) ×ˢ Finset.range S).filter fun p => x ∈ p.1) =
      ((Finset.univ : Finset (Finset Site)).filter fun X => x ∈ X) ×ˢ Finset.range S := by
    ext p; simp only [Finset.mem_filter, Finset.mem_product]; tauto
  rw [h1, Finset.sum_product]
  refine Finset.sum_le_sum fun X _ => ?_
  refine (mul_le_mul_of_nonneg_right (hv X) (Real.exp_pos _).le).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases h0 : N X s = 0
  · rw [h0]; simp
  · have h2 : (X.card : ℝ) / K ≤ s := by
      rw [div_le_iff₀ hK, mul_comm]; exact (hok X s h0).2.2
    have h3 : Real.exp (B * s) * Real.exp ((X.card : ℝ) / K) ≤ Real.exp ((B + 1) * s) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    calc Real.exp (B * s) * N X s * Real.exp ((X.card : ℝ) / K)
        = (Real.exp (B * s) * Real.exp ((X.card : ℝ) / K)) * N X s := by ring
      _ ≤ Real.exp ((B + 1) * s) * N X s := mul_le_mul_of_nonneg_right h3 (hN X s)

omit [DecidableEq Site] [Fintype Site] in
lemma exp_mul_prod {n : ℕ} (B : ℝ) (N : Finset Site → ℕ → ℝ) (γ : Fin n → Finset Site × ℕ) {s : ℕ}
    (hs : ∑ i, (γ i).2 = s) : Real.exp (B * s) * ∏ i, N (γ i).1 (γ i).2 =
      ∏ i, (Real.exp (B * (γ i).2) * N (γ i).1 (γ i).2) := by
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, ← hs]
  push_cast; rfl

/-- Norm of the connected sums on a finite set of sites. -/
lemma clus_hit_fintype (G_kp : KoteckyPreissFacts) {N : Finset Site → ℕ → ℝ} {K B ν : ℝ} (hK : 0 < K)
    (hν : 0 ≤ ν) (hKν : K * ν ≤ 1) (hN : ∀ X s, 0 ≤ N X s) (hok : PolyOk K N)
    (hhit : PolyHit (B + 1) ν N) : PolyHit B ν (clusG 1 absCoef N) := by
  intro x Λ
  let S : ℕ := Λ.sup Prod.snd + 1
  have hS : ∀ p ∈ Λ, p.2 < S := fun p hp => Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hp)
  let f : Finset Site → ℕ → ℝ := fun X s => Real.exp (B * s) * N X s
  have hf : ∀ X s, 0 ≤ f X s := fun X s => mul_nonneg (Real.exp_pos _).le (hN X s)
  let v : Finset Site → ℝ := fun X => ∑ s ∈ Finset.range S, f X s
  have hvnn : ∀ X, 0 ≤ v X := fun X => Finset.sum_nonneg fun s _ => hf X s
  have hv0 : v ∅ = 0 := Finset.sum_eq_zero fun s _ => by
    have h : N ∅ s = 0 := by
      by_contra h; exact Finset.not_nonempty_empty (hok ∅ s h).1
    simp only [f, h, mul_zero]
  have h1 := (gasZ_log G_kp hv0 hK hν hKν (hit_of_polyHit (S := S) hK hN hok hhit fun X =>
    (abs_of_nonneg (hvnn X)).le) {x}).2.2 S
  rw [Finset.card_singleton, Nat.cast_one, one_mul] at h1
  refine le_trans ?_ h1
  -- the weight of a tuple
  let g : (n : ℕ) → (Fin n → Finset Site × ℕ) → ℝ := fun n γ =>
    absCoef n (meetRel fun i => (γ i).1) * ∏ i, f (γ i).1 (γ i).2
  have hg : ∀ n γ, 0 ≤ g n γ := fun n γ =>
    mul_nonneg (absCoef_nonneg _ _) (Finset.prod_nonneg fun i _ => hf _ _)
  let T : (n : ℕ) → Finset (Fin n → Finset Site × ℕ) := fun n =>
    (Fintype.piFinset fun _ : Fin n => (Finset.univ : Finset (Finset Site)) ×ˢ Finset.range S).filter
      fun γ => ∃ i, ¬Disjoint {x} (γ i).1
  have h2 : ∀ p ∈ Λ.filter (fun p => x ∈ p.1), Real.exp (B * p.2) * clusG 1 absCoef N p.1 p.2 ≤
      ∑ n ∈ Finset.Icc 1 S, ∑ γ ∈ (T n).filter (fun γ =>
        ((Finset.univ.biUnion fun i => (γ i).1), ∑ i, (γ i).2) = p), g n γ := by
    intro p hp
    obtain ⟨hpΛ, hx⟩ := Finset.mem_filter.mp hp
    unfold clusG
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun n _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (hS p hpΛ).le) fun n _ _ => Finset.sum_nonneg fun γ _ => hg n γ)
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun γ hγ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (s := clusIdx p.1 p.2 n) (fun γ hγ => ?_) fun γ _ _ => hg n γ)
    · refine le_of_eq ?_
      rw [mul_left_comm, exp_mul_prod B N γ (mem_clusIdx.mp hγ).2]
    · obtain ⟨h3, h4⟩ := mem_clusIdx.mp hγ
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr
          (lt_of_le_of_lt (clusIdx_sub hγ i).2 (hS p hpΛ))⟩, ?_⟩, Prod.ext h3 h4⟩
      rw [← h3] at hx
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
      exact ⟨i, by rwa [Finset.disjoint_singleton_left, not_not]⟩
  refine (Finset.sum_le_sum h2).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun n _ => ?_
  refine (Finset.sum_fiberwise_le_sum_of_sum_fiber_nonneg fun p _ =>
    Finset.sum_nonneg fun γ _ => hg n γ).trans (le_of_eq ?_)
  have h3 := sum_tuples_loads (n := n) S
    (fun X => if ∃ i, ¬Disjoint {x} (X i) then absCoef n (meetRel X) else 0) f
  rw [Finset.sum_filter]
  refine Eq.trans (Finset.sum_congr rfl fun γ _ => ?_) (h3.trans (Finset.sum_congr rfl fun X _ => ?_))
  · split_ifs
    · rfl
    · rw [zero_mul]
  · split_ifs
    · rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => hvnn (X i))]
    · rw [zero_mul]

end KP

end PCMMassGap
