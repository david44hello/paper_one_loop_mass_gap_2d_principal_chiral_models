-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSectorEnergy30B
public import PCMMassGap.Proofs.SectionThreeGasSectorCover30B
public import PCMMassGap.Proofs.SectionThreeGasSectorExp30B
import Mathlib

/-!
# Sector identity: the two expansions into families

`v1.tex` lines 1013-1022, `[SharpO4, Section 5.2]`.

* `sec_split`: the density as a sum over the sectors and over the covering families.
* `sec_families`: a sum over admissible families of atoms as a sum over patterns, covering families and sets of letters.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

/-! ### The sectors -/

/-- A product of sums of two terms, expanded over all subsets. -/
lemma sec_sum_subsets {A : Type*} [Fintype A] (f g : A → ℝ) :
    ∑ S : Finset A, ∏ a, (if a ∈ S then f a else g a) = ∏ a, (f a + g a) := by
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_ite]
  congr 1
  · exact Finset.prod_congr (by ext a; simp) fun _ _ => rfl
  · exact Finset.prod_congr (by ext a; simp) fun _ _ => rfl

/-- The profiles of all patterns with given output seeds add up to one. -/
lemma sec_partition (V : TorusConfig M m) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (q : TorusConfig M (m * 𝒟.L))
    (B : Finset (TorusBond m)) :
    ∑ Pt : Finset (Seed m 𝒟.L), (if 𝒟.secOut m Pt = B then 𝒟.secProf m Pt V tag q else 0) = 1 := by
  let f : Seed m 𝒟.L → ℝ
    | .inl e => 1 - edgeProf 𝒟.t (torusBondChord M (m * 𝒟.L) q e)
    | .inr (.inl Y) => 1 - obsProf 𝒟.W 𝒟.t (𝒟.secGap m V tag q Y)
    | .inr (.inr e) => if e ∈ B then 1 else 0
  let g : Seed m 𝒟.L → ℝ
    | .inl e => edgeProf 𝒟.t (torusBondChord M (m * 𝒟.L) q e)
    | .inr (.inl Y) => obsProf 𝒟.W 𝒟.t (𝒟.secGap m V tag q Y)
    | .inr (.inr e) => if e ∈ B then 0 else 1
  have hfg : ∀ s, f s + g s = 1 := by
    rintro (e | Y | e)
    · exact sub_add_cancel _ _
    · exact sub_add_cancel _ _
    · change (if e ∈ B then (1 : ℝ) else 0) + (if e ∈ B then 0 else 1) = 1
      split_ifs <;> norm_num
  have hsum := sec_sum_subsets f g
  rw [Finset.prod_congr rfl fun s _ => hfg s, Finset.prod_const_one] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl fun Pt _ => ?_
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, ← mul_assoc]
  have hout : ∏ e : TorusBond m, (if (.inr (.inr e) : Seed m 𝒟.L) ∈ Pt then f (.inr (.inr e)) else g (.inr (.inr e))) =
      if 𝒟.secOut m Pt = B then 1 else 0 := by
    by_cases hB : 𝒟.secOut m Pt = B
    · rw [ite_eq_left hB]
      refine Finset.prod_eq_one fun e _ => ?_
      have he : (.inr (.inr e) : Seed m 𝒟.L) ∈ Pt ↔ e ∈ B := by
        rw [← hB]; simp [secOut]
      by_cases h1 : e ∈ B
      · rw [ite_eq_left (he.2 h1)]; exact ite_eq_left h1
      · rw [ite_eq_right fun hc => h1 (he.1 hc)]; exact ite_eq_right h1
    · rw [ite_eq_right hB]
      have hex : ∃ e, ¬((.inr (.inr e) : Seed m 𝒟.L) ∈ Pt ↔ e ∈ B) := by
        by_contra hc
        push Not at hc
        exact hB (by ext e; rw [← hc e]; simp [secOut])
      obtain ⟨e, he⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
      by_cases h1 : e ∈ B
      · rw [ite_eq_right fun hc => he ⟨fun _ => h1, fun _ => hc⟩]; exact ite_eq_left h1
      · by_cases h2 : (.inr (.inr e) : Seed m 𝒟.L) ∈ Pt
        · rw [ite_eq_left h2]; exact ite_eq_right h1
        · exact absurd ⟨fun hc => absurd hc h2, fun hc => absurd hc h1⟩ he
  have hprof : (∏ e : TorusBond (m * 𝒟.L), if (.inl e : Seed m 𝒟.L) ∈ Pt then f (.inl e) else g (.inl e)) *
      (∏ Y : TorusSite m, if (.inr (.inl Y) : Seed m 𝒟.L) ∈ Pt then f (.inr (.inl Y)) else g (.inr (.inl Y))) =
      𝒟.secProf m Pt V tag q := by
    unfold secProf inSeed
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun e _ => sec_ite_eq Iff.rfl rfl rfl)
      (Finset.prod_congr rfl fun Y _ => sec_ite_eq Iff.rfl rfl rfl)
  have key := congrArg₂ (· * ·) hprof hout
  have h1 : (if 𝒟.secOut m Pt = B then 𝒟.secProf m Pt V tag q else 0) =
      𝒟.secProf m Pt V tag q * if 𝒟.secOut m Pt = B then 1 else 0 := by split_ifs <;> simp
  rw [h1]
  refine key.symm.trans ?_
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (Finset.prod_congr rfl fun e _ => sec_ite_eq Iff.rfl rfl rfl)
    (Finset.prod_congr rfl fun Y _ => sec_ite_eq Iff.rfl rfl rfl))
    (Finset.prod_congr rfl fun e _ => sec_ite_eq Iff.rfl rfl rfl)

/-- **The sectors.** At fixed fine spins and tags the density is the sum over the patterns whose output seeds are
the bad output bonds, and over the covering families whose bonds are input seeds. -/
theorem sec_split (h : 𝒟.SecOK) (hm : 𝒟.Period m) (V : TorusConfig M m)
    (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (q : TorusConfig M (m * 𝒟.L)) :
    classWeight 𝒟.T 𝒟.fam 𝒟.d0 𝒟.lists 𝒟.P 𝒟.h 𝒟.H 𝒟.b 𝒟.S (m * 𝒟.L) q *
        Real.exp (-(𝒟.b / 2) * oneLayerTrueObsAction M 𝒟.spec m (m * 𝒟.L) tag q V) =
      Real.exp (-𝒟.b * kinEnergy 𝒟.fam 𝒟.d0 (𝒟.h + 1) m 𝒟.t' V) *
        ∑ Pt : Finset (Seed m 𝒟.L), if 𝒟.secOut m Pt = badBonds M m 𝒟.t' V then
          ∑ C : Finset (Atom m 𝒟.L), if 𝒟.SecCovFam m C ∧ ∀ e ∈ covBonds C, 𝒟.inSeed m Pt e then
            𝒟.secDens m Pt C V tag q else 0
          else 0 := by
  set X := Real.exp (-(𝒟.secEnergy m V tag q + 𝒟.secReg m q)) with hX
  set Ξ := 𝒟.S.coverPart 𝒟.P 𝒟.H (m * 𝒟.L) q with hΞ
  have hE := sec_energy h V tag q
  have hR := sec_regular h hm q
  have hleft : classWeight 𝒟.T 𝒟.fam 𝒟.d0 𝒟.lists 𝒟.P 𝒟.h 𝒟.H 𝒟.b 𝒟.S (m * 𝒟.L) q *
      Real.exp (-(𝒟.b / 2) * oneLayerTrueObsAction M 𝒟.spec m (m * 𝒟.L) tag q V) =
      Real.exp (-𝒟.b * kinEnergy 𝒟.fam 𝒟.d0 (𝒟.h + 1) m 𝒟.t' V) * (X * Ξ) := by
    change Real.exp (-𝒟.b * kinEnergy 𝒟.fam 𝒟.d0 𝒟.h (m * 𝒟.L) 𝒟.t q -
      𝒟.S.regularPart 𝒟.T 𝒟.lists 𝒟.P 𝒟.H 𝒟.b (m * 𝒟.L) q) * Ξ * _ = _
    rw [mul_right_comm, ← Real.exp_add, ← mul_assoc, hX, ← Real.exp_add, hR]
    congr 2
    linarith
  rw [hleft]
  congr 1
  have hsector : ∀ Pt : Finset (Seed m 𝒟.L), 𝒟.secOut m Pt = badBonds M m 𝒟.t' V →
      (∑ C : Finset (Atom m 𝒟.L), if 𝒟.SecCovFam m C ∧ ∀ e ∈ covBonds C, 𝒟.inSeed m Pt e then
        𝒟.secDens m Pt C V tag q else 0) = 𝒟.secProf m Pt V tag q * (X * Ξ) := by
    intro Pt hout
    by_cases hp : 𝒟.secProf m Pt V tag q = 0
    · rw [hp, zero_mul]
      refine Finset.sum_eq_zero fun C _ => ?_
      have : 𝒟.secDens m Pt C V tag q = 0 := by unfold secDens; rw [hp]; ring
      rw [this, ite_self]
    · have hg := SecGood.of_prof h hout hp
      have hbad : ∀ e, 𝒟.t < torusBondChord M (m * 𝒟.L) q e → 𝒟.inSeed m Pt e := by
        intro e he
        by_contra hc
        have := hg.edge e hc
        linarith [h.t_pos]
      rw [hΞ, sec_cover_expand h hm q, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun C _ => ?_
      have hiff : (𝒟.SecCovFam m C ∧ covBonds C = badBonds M (m * 𝒟.L) 𝒟.t q) ↔
          ((𝒟.SecCovFam m C ∧ ∀ e ∈ covBonds C, 𝒟.inSeed m Pt e) ∧ 𝒟.SecTest m Pt (covBonds C) q) := by
        constructor
        · rintro ⟨h1, h2⟩
          have h3 : ∀ e, e ∈ covBonds C ↔ 𝒟.t < torusBondChord M (m * 𝒟.L) q e := by
            intro e; rw [h2]; simp [badBonds]
          exact ⟨⟨h1, fun e he => hbad e ((h3 e).1 he)⟩, fun e _ => h3 e⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨h1, ?_⟩
          ext e
          simp only [badBonds, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun he => (h3 e (h2 e he)).1 he, fun he => (h3 e (hbad e he)).2 he⟩
      unfold secDens
      by_cases h1 : 𝒟.SecCovFam m C ∧ ∀ e ∈ covBonds C, 𝒟.inSeed m Pt e
      · by_cases h2 : 𝒟.SecTest m Pt (covBonds C) q
        · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hiff.2 ⟨h1, h2⟩)]; ring
        · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right fun hc => h2 (hiff.1 hc).2]; ring
      · rw [ite_eq_right h1, ite_eq_right fun hc => h1 (hiff.1 hc).1]; ring
  have hpart := sec_partition (𝒟 := 𝒟) V tag q (badBonds M m 𝒟.t' V)
  calc X * Ξ = (∑ Pt : Finset (Seed m 𝒟.L), if 𝒟.secOut m Pt = badBonds M m 𝒟.t' V then
        𝒟.secProf m Pt V tag q else 0) * (X * Ξ) := by rw [hpart, one_mul]
    _ = _ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun Pt _ => ?_
        by_cases hP : 𝒟.secOut m Pt = badBonds M m 𝒟.t' V
        · rw [ite_eq_left hP, ite_eq_left hP, hsector Pt hP]
        · rw [ite_eq_right hP, ite_eq_right hP, zero_mul]

/-! ### The families -/

/-- An atom that is a seed. -/
def SecSeed (α : Atom m 𝒟.L) : Prop := ∃ s, α = .seed s

omit [NeZero m] in
lemma sec_not_cov_seed {α : Atom m 𝒟.L} (hα : SecSeed α) : ¬α.IsCov := by
  obtain ⟨s, rfl⟩ := hα
  exact fun hc => hc

lemma sec_covInv_not {α : Atom m 𝒟.L} (hα : ¬α.IsCov) : α.covInv = ∅ := by
  cases α with
  | covB x X D s g => exact absurd trivial hα
  | covW X D => exact absurd trivial hα
  | _ => rfl

/-- The three parts of a family: its covering labels and its letters. -/
noncomputable def secCovPart (Γ : Finset (Atom m 𝒟.L)) : Finset (Atom m 𝒟.L) := Γ.filter Atom.IsCov

/-- The letters of a family. -/
noncomputable def secLetPart (Γ : Finset (Atom m 𝒟.L)) : Finset (Atom m 𝒟.L) :=
  Γ.filter fun α => ¬α.IsCov ∧ ∀ s, α ≠ .seed s

/-- The family of a pattern, covering labels and letters. -/
noncomputable def secJoin (Pt : Finset (Seed m 𝒟.L)) (C A : Finset (Atom m 𝒟.L)) : Finset (Atom m 𝒟.L) :=
  Pt.image Atom.seed ∪ (C ∪ A)

lemma sec_mem_patOf {Γ : Finset (Atom m 𝒟.L)} {s : Seed m 𝒟.L} : s ∈ patOf Γ ↔ Atom.seed s ∈ Γ := by
  unfold patOf; simp

lemma sec_covBonds_part (Γ : Finset (Atom m 𝒟.L)) : covBonds (𝒟.secCovPart (m := m) Γ) = covBonds Γ := by
  ext e
  simp only [covBonds, secCovPart, Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨α, ⟨h1, -⟩, h2⟩; exact ⟨α, h1, h2⟩
  · rintro ⟨α, h1, h2⟩
    refine ⟨α, ⟨h1, ?_⟩, h2⟩
    by_contra hc
    rw [sec_covInv_not hc] at h2
    exact Finset.notMem_empty e h2

lemma sec_outInv (Γ : Finset (Atom m 𝒟.L)) : outInv Γ = 𝒟.secOut m (patOf Γ) := by
  ext e
  simp only [outInv, secOut, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, sec_mem_patOf]
  constructor
  · rintro ⟨α, h1, h2⟩
    cases α with
    | seed s =>
      rcases s with e' | Y | e'
      · exact absurd h2 (Finset.notMem_empty e)
      · exact absurd h2 (Finset.notMem_empty e)
      · have : e = e' := Finset.mem_singleton.1 h2
        rw [this]; exact h1
    | _ => exact absurd h2 (Finset.notMem_empty e)
  · exact fun h1 => ⟨_, h1, Finset.mem_singleton_self e⟩

/-- Admissible families in terms of their parts. -/
lemma sec_adm_iff (Γ : Finset (Atom m 𝒟.L)) :
    𝒟.Adm m Γ ↔ (𝒟.SecCovFam m (𝒟.secCovPart (m := m) Γ) ∧
      ∀ e ∈ covBonds (𝒟.secCovPart (m := m) Γ), 𝒟.inSeed m (patOf Γ) e) ∧
      𝒟.secLetPart (m := m) Γ ⊆ 𝒟.secLetters m (patOf Γ) := by
  rw [sec_covBonds_part]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨⟨fun α hα => (Finset.mem_filter.1 hα).2, fun α hα => ?_, fun α hα β hβ hne => ?_⟩, h4⟩, fun α hα => ?_⟩
    · obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hα
      exact h2 α k1 k2
    · obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hα
      obtain ⟨l1, l2⟩ := Finset.mem_filter.1 hβ
      exact h3 α k1 β l1 k2 l2 hne
    · obtain ⟨k1, k2, k3⟩ := Finset.mem_filter.1 hα
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, k2, k3, h1 α k1⟩
  · rintro ⟨⟨⟨-, h2, h3⟩, h4⟩, h5⟩
    refine ⟨fun α hα => ?_, fun α hα hc => h2 α (Finset.mem_filter.2 ⟨hα, hc⟩), fun α hα β hβ hc hc' hne =>
      h3 α (Finset.mem_filter.2 ⟨hα, hc⟩) β (Finset.mem_filter.2 ⟨hβ, hc'⟩) hne, h4⟩
    by_cases hc : α.IsCov
    · cases α with
      | covB x X D s g => trivial
      | covW X D => trivial
      | _ => exact absurd hc not_false
    · by_cases hs : ∃ s, α = .seed s
      · obtain ⟨s, rfl⟩ := hs
        trivial
      · push Not at hs
        exact (Finset.mem_filter.1 (h5 (Finset.mem_filter.2 ⟨hα, hc, hs⟩))).2.2.2

lemma sec_join_parts (Γ : Finset (Atom m 𝒟.L)) :
    𝒟.secJoin (m := m) (patOf Γ) (𝒟.secCovPart (m := m) Γ) (𝒟.secLetPart (m := m) Γ) = Γ := by
  ext α
  simp only [secJoin, secCovPart, secLetPart, Finset.mem_union, Finset.mem_image, Finset.mem_filter, sec_mem_patOf]
  constructor
  · rintro (⟨s, hs, rfl⟩ | ⟨h1, -⟩ | ⟨h1, -⟩)
    exacts [hs, h1, h1]
  · intro hα
    by_cases hs : ∃ s, α = .seed s
    · obtain ⟨s, rfl⟩ := hs
      exact Or.inl ⟨s, hα, rfl⟩
    · push Not at hs
      by_cases hc : α.IsCov
      · exact Or.inr (Or.inl ⟨hα, hc⟩)
      · exact Or.inr (Or.inr ⟨hα, hc, hs⟩)

omit [NeZero m] in
lemma sec_seed_inj {s s' : Seed m 𝒟.L} (hs : (Atom.seed s : Atom m 𝒟.L) = .seed s') : s = s' := by
  injection hs

lemma sec_parts_join {Pt : Finset (Seed m 𝒟.L)} {C A : Finset (Atom m 𝒟.L)} (hC : ∀ α ∈ C, α.IsCov)
    (hA : A ⊆ 𝒟.secLetters m Pt) :
    patOf (𝒟.secJoin (m := m) Pt C A) = Pt ∧ 𝒟.secCovPart (m := m) (𝒟.secJoin (m := m) Pt C A) = C ∧
      𝒟.secLetPart (m := m) (𝒟.secJoin (m := m) Pt C A) = A := by
  have hA' : ∀ α ∈ A, ¬α.IsCov ∧ ∀ s, α ≠ .seed s := fun α hα =>
    ⟨(Finset.mem_filter.1 (hA hα)).2.1, (Finset.mem_filter.1 (hA hα)).2.2.1⟩
  refine ⟨?_, ?_, ?_⟩
  · ext s
    rw [sec_mem_patOf]
    simp only [secJoin, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨s', hs', he⟩ | h1 | h1)
      · rwa [← sec_seed_inj he]
      · exact absurd (hC _ h1) fun hc => hc
      · exact absurd rfl ((hA' _ h1).2 s)
    · exact fun hs => Or.inl ⟨s, hs, rfl⟩
  · ext α
    simp only [secCovPart, secJoin, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨s, -, rfl⟩ | h1 | h1, hc⟩
      · exact absurd hc fun hc => hc
      · exact h1
      · exact absurd hc (hA' _ h1).1
    · exact fun h1 => ⟨Or.inr (Or.inl h1), hC _ h1⟩
  · ext α
    simp only [secLetPart, secJoin, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨s, -, rfl⟩ | h1 | h1, hc, hs⟩
      · exact absurd rfl (hs s)
      · exact absurd (hC _ h1) hc
      · exact h1
    · exact fun h1 => ⟨Or.inr (Or.inr h1), hA' _ h1⟩

/-- The integral of a family. -/
noncomputable def secTerm (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (V : TorusConfig M m)
    (x : Finset (Seed m 𝒟.L) × Finset (Atom m 𝒟.L) × Finset (Atom m 𝒟.L)) : ℝ :=
  ∑ tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L, (∏ Y, 𝒟.spec.b_wt (tag Y)) *
    ∫ ω, 𝒟.secInt m x.1 x.2.1 x.2.2 V tag ω ∂((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.law m x.1))

lemma sec_phi_eq (V : TorusConfig M m) {Γ : Finset (Atom m 𝒟.L)} (hΓ : 𝒟.Adm m Γ) :
    𝒟.phi m 𝒟.t' Γ V = 𝒟.secTerm m V (patOf Γ, 𝒟.secCovPart (m := m) Γ, 𝒟.secLetPart (m := m) Γ) := by
  unfold phi secTerm
  rw [ite_eq_left hΓ]
  refine Finset.sum_congr rfl fun tag _ => ?_
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  unfold secInt
  rw [sec_covBonds_part, mul_assoc]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not Γ Atom.IsCov]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not (Γ.filter fun α => ¬α.IsCov) fun α => ∀ s, α ≠ .seed s]
  have h1 : ∏ α ∈ (Γ.filter fun α => ¬α.IsCov).filter (fun α => ¬∀ s, α ≠ .seed s),
      𝒟.atomVal m 𝒟.t' (patOf Γ) V ω.1 tag ω.2 α = 1 := by
    refine Finset.prod_eq_one fun α hα => ?_
    have h2 := (Finset.mem_filter.1 hα).2
    push Not at h2
    obtain ⟨s, rfl⟩ := h2
    rfl
  rw [h1, mul_one, Finset.filter_filter]
  rfl

/-- **The families.** A sum over admissible families is a sum over patterns, covering families and sets of
letters. The sum over the letters is the product of `1 + letter`. -/
theorem sec_families (V : TorusConfig M m) (B : Finset (TorusBond m))
    (hint : ∀ (Pt : Finset (Seed m 𝒟.L)) (C A : Finset (Atom m 𝒟.L)), (∀ α ∈ C, α.IsCov) →
      (∀ α ∈ A, 𝒟.SecLetter m Pt α) → ∀ tag, Integrable (𝒟.secInt m Pt C A V tag)
        ((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.law m Pt))) :
    ∑ Γ : Finset (Atom m 𝒟.L), (if outInv Γ = B then 𝒟.phi m 𝒟.t' Γ V else 0) =
      ∑ Pt : Finset (Seed m 𝒟.L), if 𝒟.secOut m Pt = B then
        ∑ C : Finset (Atom m 𝒟.L), if 𝒟.SecCovFam m C ∧ ∀ e ∈ covBonds C, 𝒟.inSeed m Pt e then
          ∑ tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L, (∏ Y, 𝒟.spec.b_wt (tag Y)) *
            ∫ ω, 𝒟.coreVal m 𝒟.t' Pt (covBonds C) V ω.1 tag ω.2 *
                (∏ α ∈ C, 𝒟.atomVal m 𝒟.t' Pt V ω.1 tag ω.2 α) *
                ∏ α ∈ 𝒟.secLetters m Pt, (1 + 𝒟.atomVal m 𝒟.t' Pt V ω.1 tag ω.2 α)
              ∂((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.law m Pt))
          else 0
        else 0 := by
  let good : Finset (Seed m 𝒟.L) × Finset (Atom m 𝒟.L) × Finset (Atom m 𝒟.L) → Prop := fun x =>
    𝒟.secOut m x.1 = B ∧ (𝒟.SecCovFam m x.2.1 ∧ ∀ e ∈ covBonds x.2.1, 𝒟.inSeed m x.1 e) ∧
      x.2.2 ⊆ 𝒟.secLetters m x.1
  -- the right-hand side as a sum over triples
  have hR : ∀ (Pt : Finset (Seed m 𝒟.L)) (C : Finset (Atom m 𝒟.L)), 𝒟.SecCovFam m C →
      (∑ tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L, (∏ Y, 𝒟.spec.b_wt (tag Y)) *
        ∫ ω, 𝒟.coreVal m 𝒟.t' Pt (covBonds C) V ω.1 tag ω.2 *
            (∏ α ∈ C, 𝒟.atomVal m 𝒟.t' Pt V ω.1 tag ω.2 α) *
            ∏ α ∈ 𝒟.secLetters m Pt, (1 + 𝒟.atomVal m 𝒟.t' Pt V ω.1 tag ω.2 α)
          ∂((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.law m Pt))) =
        ∑ A ∈ (𝒟.secLetters m Pt).powerset, 𝒟.secTerm m V (Pt, C, A) := by
    intro Pt C hC
    unfold secTerm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun tag _ => ?_
    dsimp only
    rw [← Finset.mul_sum]
    congr 1
    refine Eq.trans ?_ (integral_finsetSum (𝒟.secLetters m Pt).powerset fun A hA =>
      hint Pt C A hC.1 (fun α hα => (Finset.mem_filter.1 (Finset.mem_powerset.1 hA hα)).2) tag)
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [Finset.prod_one_add, Finset.mul_sum]
    rfl
  have hright : (∑ Pt : Finset (Seed m 𝒟.L), if 𝒟.secOut m Pt = B then
        ∑ C : Finset (Atom m 𝒟.L), if 𝒟.SecCovFam m C ∧ ∀ e ∈ covBonds C, 𝒟.inSeed m Pt e then
          ∑ tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L, (∏ Y, 𝒟.spec.b_wt (tag Y)) *
            ∫ ω, 𝒟.coreVal m 𝒟.t' Pt (covBonds C) V ω.1 tag ω.2 *
                (∏ α ∈ C, 𝒟.atomVal m 𝒟.t' Pt V ω.1 tag ω.2 α) *
                ∏ α ∈ 𝒟.secLetters m Pt, (1 + 𝒟.atomVal m 𝒟.t' Pt V ω.1 tag ω.2 α)
              ∂((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.law m Pt))
          else 0
        else 0) = ∑ x ∈ Finset.univ.filter good, 𝒟.secTerm m V x := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun Pt _ => ?_
    rw [Fintype.sum_prod_type]
    by_cases hP : 𝒟.secOut m Pt = B
    · rw [ite_eq_left hP]
      refine Finset.sum_congr rfl fun C _ => ?_
      by_cases hC : 𝒟.SecCovFam m C ∧ ∀ e ∈ covBonds C, 𝒟.inSeed m Pt e
      · rw [ite_eq_left hC, hR Pt C hC.1, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext A
        simp only [Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hA => ⟨hP, hC, hA⟩, fun hA => hA.2.2⟩
      · rw [ite_eq_right hC]
        exact (Finset.sum_eq_zero fun A _ => ite_eq_right fun hc => hC hc.2.1).symm
    · rw [ite_eq_right hP]
      exact (Finset.sum_eq_zero fun C _ => Finset.sum_eq_zero fun A _ => ite_eq_right fun hc => hP hc.1).symm
  rw [hright]
  -- the left-hand side
  have hleft : ∀ Γ : Finset (Atom m 𝒟.L), (if outInv Γ = B then 𝒟.phi m 𝒟.t' Γ V else 0) =
      if outInv Γ = B ∧ 𝒟.Adm m Γ then 𝒟.phi m 𝒟.t' Γ V else 0 := by
    intro Γ
    by_cases h1 : outInv Γ = B
    · by_cases h2 : 𝒟.Adm m Γ
      · rw [ite_eq_left h1, ite_eq_left ⟨h1, h2⟩]
      · rw [ite_eq_left h1, ite_eq_right fun hc => h2 hc.2]
        unfold phi
        exact ite_eq_right h2
    · rw [ite_eq_right h1, ite_eq_right fun hc => h1 hc.1]
  simp_rw [hleft]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun Γ _ => (patOf Γ, 𝒟.secCovPart (m := m) Γ, 𝒟.secLetPart (m := m) Γ))
    (fun x _ => 𝒟.secJoin (m := m) x.1 x.2.1 x.2.2) ?_ ?_ ?_ ?_ ?_
  · intro Γ hΓ
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hΓ
    obtain ⟨h3, h4⟩ := (sec_adm_iff Γ).1 h2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [← h1, sec_outInv], h3, h4⟩
  · rintro ⟨Pt, C, A⟩ hx
    obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hx
    obtain ⟨p1, p2, p3⟩ := sec_parts_join (𝒟 := 𝒟) h2.1.1 h3
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [sec_outInv, p1]; exact h1
    · rw [sec_adm_iff, p1, p2, p3]; exact ⟨h2, h3⟩
  · exact fun Γ _ => sec_join_parts Γ
  · rintro ⟨Pt, C, A⟩ hx
    obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hx
    obtain ⟨p1, p2, p3⟩ := sec_parts_join (𝒟 := 𝒟) h2.1.1 h3
    dsimp only
    rw [p1, p2, p3]
  · exact fun Γ hΓ => sec_phi_eq V (Finset.mem_filter.1 hΓ).2.2

end GasData

end PCMMassGap
